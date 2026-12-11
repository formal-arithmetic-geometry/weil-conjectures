#!/usr/bin/env perl
# Split the failing frontier of a `lake build WeilConjectures` log into import-closed work packages.
# Usage (repo root): perl bump/tools/packages.pl BUILD_LOG NPKG OUTDIR
# Writes OUTDIR/package-modules.tsv, failing-modules.tsv, errors-by-dir.tsv and prints a summary.
# A module is "unbuilt" if it failed (✖ in the log) or imports an unbuilt module. Failing modules
# are cut into NPKG packages in path order; an unbuilt module joins package P iff all its failing
# ancestors lie in P, otherwise it is in POOL. Every import edge is then checked for closedness.
use strict; use warnings; use File::Find;
my ($log, $npkg, $out) = @ARGV; $npkg //= 10; $out //= 'bump';
my (%imports, @mods);
find({ no_chdir => 1, wanted => sub {
  return unless /\.lean$/; my $f = $File::Find::name; (my $m = $f) =~ s/\.lean$//; $m =~ s{/}{.}g;
  push @mods, $m; open my $h, '<', $f or die; my @i;
  while (<$h>) { push @i, $1 if /^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(WeilConjectures\.\S+)/ }
  close $h; $imports{$m} = \@i } }, 'WeilConjectures');
my %first; my @fail;
open my $L, '<', $log or die;
while (<$L>) {
  if (/^error: (WeilConjectures\/\S+?)\.lean:\d+:\d+: (.*)/) { my ($p, $e) = ($1, $2); (my $m = $p) =~ s{/}{.}g; $first{$m} //= $e }
  push @fail, $1 if /^✖ \[\d+\/\d+\] Building (\S+)/;
}
my %isfail = map { $_ => 1 } @fail; @fail = sort keys %isfail;
my %idx; @idx{@fail} = 0 .. $#fail;
our $NB = int(@fail / 8) + 1;
# reverse edges
my %rdeps; for my $m (@mods) { push @{$rdeps{$_}}, $m for @{$imports{$m}} }
# failing-ancestor bitsets, by memoised DFS over imports
my %anc;
sub anc { my $m = shift; return $anc{$m} if defined $anc{$m}; my $v = "\0" x $NB; $anc{$m} = $v;
  vec($v, $idx{$m}, 1) = 1 if $isfail{$m}; for (@{$imports{$m} // []}) { $v |= anc($_) } return $anc{$m} = $v }
my @unbuilt = grep { anc($_) =~ /[^\0]/ } sort @mods; my %isunb = map { $_ => 1 } @unbuilt;
# components of the unbuilt subgraph
my %comp; my $nc = 0;
for my $m (@unbuilt) { next if defined $comp{$m}; $nc++; my @st = ($m); $comp{$m} = $nc;
  while (@st) { my $x = pop @st; for my $y (@{$imports{$x}}, @{$rdeps{$x} // []}) {
    next unless $isunb{$y} && !defined $comp{$y}; $comp{$y} = $nc; push @st, $y } } }
my %csize; $csize{$comp{$_}}++ for @unbuilt;
# packages of failing modules in path order
my $per = int((@fail + $npkg - 1) / $npkg) || 1; my %pkgOf;
for my $i (0 .. $#fail) { $pkgOf{$fail[$i]} = sprintf 'P%02d', int($i / $per) + 1 }
my %pkgBits; for my $f (@fail) { vec($pkgBits{$pkgOf{$f}} //= "\0" x $NB, $idx{$f}, 1) = 1 }
my %assign;
for my $m (@unbuilt) { my $a = anc($m); $assign{$m} = 'POOL';
  for my $p (sort keys %pkgBits) { my $b = $pkgBits{$p}; my $x = $a & ~$b; $x =~ s/\0+$//;
    if ($x !~ /[^\0]/) { $assign{$m} = $p; last } } }
my $viol = 0; for my $m (@unbuilt) { next if $assign{$m} eq 'POOL';
  for (@{$imports{$m}}) { $viol++ if $isunb{$_} && $assign{$_} ne $assign{$m} } }
open my $P, '>', "$out/package-modules.tsv" or die; print $P "$assign{$_}\t$_\n" for @unbuilt; close $P;
my %cnt; $cnt{$assign{$_}}++ for @unbuilt;
my %ndep; for my $m (@unbuilt) { my $a = anc($m); for my $f (@fail) { $ndep{$f}++ if vec($a, $idx{$f}, 1) && $m ne $f } }
open my $F, '>', "$out/failing-modules.tsv" or die;
print $F "package\tmodule\tdependents\tfirst error\n";
for my $f (@fail) { my $e = substr($first{$f} // '(no error line: see log)', 0, 150);
  print $F "$pkgOf{$f}\t$f\t", ($ndep{$f} // 0), "\t$e\n" } close $F;
my (%dfail, %dunb, %derr);
for my $m (@unbuilt) { (my $d = $m) =~ s/\.[^.]+$//; $dunb{$d}++; if ($isfail{$m}) { $dfail{$d}++;
  my $e = substr($first{$m} // '?', 0, 60); $derr{$d}{$e}++ } }
open my $D, '>', "$out/errors-by-dir.tsv" or die; print $D "directory\tfailing\tfailing or blocked\tfirst errors\n";
for my $d (sort keys %dunb) { my $e = join ' | ', map { "$derr{$d}{$_}× $_" } sort { $derr{$d}{$b} <=> $derr{$d}{$a} } keys %{$derr{$d} // {}};
  print $D "$d\t", ($dfail{$d} // 0), "\t$dunb{$d}\t$e\n" } close $D;
printf "modules %d, failing %d, unbuilt %d, built %d\n", scalar @mods, scalar @fail, scalar @unbuilt, @mods - @unbuilt;
printf "components of the unbuilt graph: %d (largest %d)\n", $nc, (sort { $b <=> $a } values %csize)[0] // 0;
print "import-closedness violations: $viol\n";
print "$_\t$cnt{$_}\n" for sort keys %cnt;
