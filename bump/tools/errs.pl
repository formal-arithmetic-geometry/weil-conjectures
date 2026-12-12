#!/usr/bin/env perl
# Split the diagnostics of a lake build log per module into DIR/<Module>.txt (errors and warnings).
use strict; use warnings;
my $dir = shift; mkdir $dir; my ($fh, $cur);
while (<>) {
  if (/^(error|warning): (WeilConjectures\/\S+?)\.lean:\d+:\d+:/) {
    my $p = $2; (my $m = $p) =~ s{/}{.}g;
    if (!defined $cur || $cur ne $m) { close $fh if $fh; open $fh, '>>', "$dir/$m.txt" or die; $cur = $m }
  } elsif (/^(✔|⚠|✖|info:|trace:|Build|Some required|EXIT=)/ || /^(error|warning): /) { close $fh if $fh; undef $fh; undef $cur; next }
  print $fh $_ if $fh;
}
