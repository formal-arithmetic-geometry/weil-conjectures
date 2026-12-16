#!/usr/bin/env perl
# List failing modules of a lake build log with their first error: "Module<TAB>first error".
use strict; use warnings;
my (%first, @order, $cur);
my @lines = <>;
for (@lines) {
  if (/^error: (WeilConjectures\/\S+?)\.lean:\d+:\d+: (.*)/) {
    my ($p, $e) = ($1, $2); (my $m = $p) =~ s{/}{.}g; $first{$m} //= substr($e, 0, 120);
  }
}
for (@lines) {
  if (/^✖ \[\d+\/\d+\] Building (\S+)/) {
    my $m = $1; push @order, $m; print "$m\t", ($first{$m} // '(see log)'), "\n";
  }
}
