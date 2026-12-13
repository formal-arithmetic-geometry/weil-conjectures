#!/usr/bin/env perl
# Markdown table of the frontier packages from bump/failing-modules.tsv and bump/package-modules.tsv.
use strict; use warnings;
my $dir = shift // 'bump';
my (%cnt, %fail);
open my $P, '<', "$dir/package-modules.tsv" or die; while (<$P>) { chomp; my ($p) = split /\t/; $cnt{$p}++ } close $P;
open my $F, '<', "$dir/failing-modules.tsv" or die; <$F>;
while (<$F>) { chomp; my ($p, $m, $d) = split /\t/; $m =~ s/^WeilConjectures\.//; $m =~ s{\.}{/}g; push @{$fail{$p}}, "`$m` ($d)" }
close $F;
print "| Package | Failing modules | Modules in package | Failing modules (dependents) |\n|---|---|---|---|\n";
for my $p (sort keys %fail) { printf "| %s | %d | %d | %s |\n", $p, scalar @{$fail{$p}}, $cnt{$p}, join('<br>', @{$fail{$p}}) }
printf "| P09 | 0 | %d | blocked behind several of the packages above |\n", $cnt{P09} // 0 if $cnt{P09};
