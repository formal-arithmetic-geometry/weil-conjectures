#!/usr/bin/env perl
# Print names declared under @[deprecated ... (since := "D")] with D >= $ARGV[0], for the files given.
use strict; use warnings;
my $min = shift;
for my $f (@ARGV) {
  open my $fh, '<', $f or next; my @l = <$fh>; close $fh;
  my @ns;
  for my $i (0..$#l) {
    my $s = $l[$i];
    if ($s =~ /^namespace\s+(\S+)/) { push @ns, $1 }
    elsif ($s =~ /^end\s+(\S+)/ && @ns && $ns[-1] eq $1) { pop @ns }
    next unless $s =~ /deprecated/ && $s =~ /since\s*:=\s*"(\d{4}-\d{2}-\d{2})"/;
    next if $1 lt $min;
    for my $j ($i..($i+3 > $#l ? $#l : $i+3)) {
      if ($l[$j] =~ /\b(?:alias|theorem|lemma|def|abbrev|instance|structure|class)\s+([^\s:(\[{]+)/) {
        my $n = $1; $n =~ s/^_root_\.// ? print "$n\n" : print join('.', @ns, $n), "\n"; last;
      }
    }
  }
}
