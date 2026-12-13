#!/usr/bin/env perl
# Merge the warnings of several lake build logs: for every file keep the warning blocks of the
# LAST log (in argument order) that reports diagnostics for it, and drop files that failed (error)
# in that log. Prints the merged blocks in `lake build` format, usable by fixwarn.pl.
use strict; use warnings;
my %blocks; my %err;
for my $log (@ARGV) {
  open my $h, '<', $log or die; my (%b, %e, $cur, $buf);
  my $flush = sub { if (defined $cur) { push @{$b{$cur}}, $buf } undef $cur; };
  while (my $l = <$h>) {
    if ($l =~ /^(warning|error): (WeilConjectures\/\S+?\.lean):\d+:\d+:/) {
      $flush->(); if ($1 eq 'error') { $e{$2} = 1; next } $cur = $2; $buf = $l; next }
    if ($l =~ /^(✔|⚠|✖|info:|trace:|Build|Some required|EXIT=|error:|warning:|- )/) { $flush->(); next }
    $buf .= $l if defined $cur;
  }
  $flush->();
  for my $f (keys %b, keys %e) { delete $blocks{$f}; delete $err{$f} }
  $blocks{$_} = $b{$_} for keys %b; $err{$_} = 1 for keys %e;
}
for my $f (sort keys %blocks) { next if $err{$f}; print @{$blocks{$f}} }
