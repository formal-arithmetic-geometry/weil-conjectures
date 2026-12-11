#!/usr/bin/env perl
# Check that the long-declaration packages LD1-LD4 are import-closed: every import of a module in an LD
# package either builds (is not in package-modules.tsv) or is in the same LD package.
# Usage (repo root): perl bump/tools/ldcheck.pl bump/long-declarations.tsv bump/package-modules.tsv
use strict; use warnings;
my ($ld, $pm) = @ARGV;
my %unbuilt; open my $P, '<', $pm or die; while (<$P>) { chomp; my ($p, $m) = split /\t/; $unbuilt{$m} = $p } close $P;
my (%pkg, $n); open my $L, '<', $ld or die; <$L>;
while (<$L>) { chomp; my ($p, $f) = split /\t/; (my $m = $f) =~ s/\.lean$//; $m =~ s{/}{.}g; $pkg{$m} = $p }
close $L;
my ($edges, $viol, %blocked) = (0, 0);
for my $m (sort grep { $pkg{$_} =~ /^LD/ } keys %pkg) {
  if ($unbuilt{$m}) { $blocked{$pkg{$m}}++ }
  (my $f = $m) =~ s{\.}{/}g; open my $h, '<', "$f.lean" or die "$f";
  while (<$h>) {
    next unless /^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(WeilConjectures\.\S+)/; my $i = $1; $edges++;
    next unless $unbuilt{$i};                              # import builds
    next if ($pkg{$i} // '') eq $pkg{$m};                   # same LD package
    $viol++; print "violation: $m ($pkg{$m}) imports unbuilt $i ($unbuilt{$i})\n";
  }
}
print "LD modules ", scalar(grep { /^LD/ } values %pkg), ", import edges $edges, violations $viol\n";
print "blocked modules in $_: $blocked{$_}\n" for sort keys %blocked;
