#!/usr/bin/env perl
# Drop names from `attribute [local implicit_reducible] ...` lists that are already reducible in
# Mathlib v4.37.0-rc2 (`HomotopyCategory` is `@[reducible]`, `HomologicalComplex.single` is
# `@[implicit_reducible]`), which is now an error. Removes the statement if its list becomes empty.
use strict; use warnings;
my $names = qr/(?<![\w.'])(?:HomotopyCategory|HomologicalComplex\.single)(?![\w.'])/;
local $/; my $n = 0;
for my $f (@ARGV) {
  open my $h, '<', $f or die; my $s = <$h>; close $h; my $o = $s;
  $s =~ s{^attribute \[local implicit_reducible\]((?:[ \n]+(?!theorem|lemma|def|instance|private|noncomputable|@|/|--|set_option|open|namespace|section|variable|attribute|universe|end\b|abbrev)\S+)+)\n}{
    my $b = $1; my @t = grep { !/^$names$/ } ($b =~ /(\S+)/g);
    @t ? "attribute [local implicit_reducible] " . join(' ', @t) . "\n" : '' }gme;
  next if $s eq $o; $n++; open $h, '>', $f or die; print $h $s; close $h;
}
print "changed $n files\n";
