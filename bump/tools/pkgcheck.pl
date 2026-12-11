#!/usr/bin/env perl
# Check that the work packages are import-closed in package order: every import of a module in
# package P builds, or is in P, or is in a package that P depends on (P09 depends on P01-P08;
# P01-P08 and LD1-LD3 depend on nothing). Also checks that every unbuilt module is in exactly one
# package. Usage (repo root):
#   perl bump/tools/pkgcheck.pl bump/package-modules.tsv bump/long-declarations.tsv EXTRA...
# EXTRA are "PKG=Module" assignments of built modules (the W2/W3 files).
use strict; use warnings;
my ($pm, $ld, @extra) = @ARGV;
my (%pkg, %unbuilt, $dup);
open my $P, '<', $pm or die; while (<$P>) { chomp; my ($p, $m) = split /\t/; $dup++ if $pkg{$m}; $pkg{$m} = $p; $unbuilt{$m} = 1 } close $P;
open my $L, '<', $ld or die; <$L>;
while (<$L>) { chomp; my ($p, $f) = split /\t/; next unless $p =~ /^LD/; (my $m = $f) =~ s/\.lean$//; $m =~ s{/}{.}g;
  die "LD module $m is unbuilt\n" if $unbuilt{$m}; $pkg{$m} //= $p; $dup++ if $pkg{$m} ne $p }
close $L;
for (@extra) { my ($p, $m) = split /=/; die "$m is unbuilt\n" if $unbuilt{$m}; $pkg{$m} //= $p }
my %after = (P09 => { map { sprintf('P%02d', $_) => 1 } 1 .. 8 });
my ($edges, $viol) = (0, 0); my %n;
for my $m (sort keys %pkg) {
  my $p = $pkg{$m}; $n{$p}++; (my $f = $m) =~ s{\.}{/}g; open my $h, '<', "$f.lean" or die "$f";
  while (<$h>) {
    next unless /^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(WeilConjectures\.\S+)/; my $i = $1; $edges++;
    next unless $unbuilt{$i}; my $q = $pkg{$i};
    next if $q eq $p || $after{$p}{$q};
    $viol++; print "violation: $m ($p) imports $i ($q)\n";
  }
}
print "$_\t$n{$_}\n" for sort keys %n;
print "modules ", scalar(keys %pkg), ", import edges $edges, violations $viol, duplicate assignments ", ($dup // 0), "\n";
