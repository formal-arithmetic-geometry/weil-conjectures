#!/usr/bin/env perl
# Approximate linter.longDeclaration: commands with > 200 code lines (blank/comment lines excluded).
# A command starts at a column-0 line that is not a continuation; prints file:line:count.
use strict; use warnings;
my $lim = 200;
for my $f (@ARGV) {
  open my $fh, '<', $f or next; my @l = <$fh>; close $fh;
  my ($start, $cnt, $incom, $depth) = (0, 0, 0, 0);
  my $flush = sub { print "$f:$start:$cnt\n" if $start && $cnt > $lim; };
  for my $i (0..$#l) {
    my $s = $l[$i];
    # block comments (docstrings included)
    if ($incom) { $incom = 0 if $s =~ /-\//; next; }
    if ($s =~ /^\s*\/-/ ) { $incom = 1 unless $s =~ /-\/\s*$/; next; }
    next if $s =~ /^\s*(--.*)?$/;
    if ($s =~ /^(?:@\[|private |protected |noncomputable |theorem |lemma |def |instance |abbrev |example |structure |class |inductive |set_option |open |namespace |section|end\b|variable|attribute|local |scoped |public |omit |include |#|irreducible_def|alias |universe |unseal |seal |macro|syntax|elab|initialize|deriving|mutual|noncomputable$)/) {
      # attribute line directly before a decl continues the same command
      if ($s =~ /^@\[/ || $s =~ /^set_option .* in\s*$/) { $flush->(); $start = $i+1; $cnt = 1; next if 1; }
      if ($start && ($l[$i-1] // '') =~ /^(@\[.*\]\s*$|set_option .* in\s*$)/) { $cnt++; next; }
      $flush->(); $start = $i+1; $cnt = 1; next;
    }
    $cnt++;
  }
  $flush->();
}
