#!/usr/bin/env perl
# Drop names that are already `@[implicit_reducible]` or `@[reducible]` in Mathlib v4.37.0-rc2 from
# `attribute [local implicit_reducible] ...` blocks: setting the attribute on them is now an error
# ("... is currently [implicit_reducible], [semireducible] or [instance_reducible] expected").
# Usage: perl bump/tools/dropreducible.pl NAMES_FILE FILE...   (one name per line, as written in
# the source). Only blocks containing such a name are rewritten; an emptied block is deleted.
use strict; use warnings; use utf8;
my $namesf = shift; open my $nf, '<:encoding(UTF-8)', $namesf or die; my %bad;
while (<$nf>) { chomp; $bad{$_} = 1 if length }
my $kw = qr/^(?:theorem|lemma|def|instance|private|protected|noncomputable|@\[|\/-|--|set_option|open|namespace|section|variable|attribute|universe|end|abbrev|omit|include|example|in|local|scoped|public|structure|class)\b/;
my $changed = 0;
for my $f (@ARGV) {
  open my $h, '<:encoding(UTF-8)', $f or die; my @l = <$h>; close $h; my @out; my $mod = 0;
  for (my $i = 0; $i < @l; $i++) {
    if ($l[$i] =~ /^attribute \[local implicit_reducible\](.*)$/) {
      my @blk = ($1); my $j = $i + 1;
      while ($j < @l && $l[$j] =~ /^  +(\S.*)$/ && $1 !~ $kw && $blk[-1] !~ /\bin\s*$/) { push @blk, $1; $j++ }
      my @tok = map { /(\S+)/g } @blk; my $in = (@tok && $tok[-1] eq 'in') ? pop @tok : undef;
      if (grep { $bad{$_} } @tok) {
        my @keep = grep { !$bad{$_} } @tok; $mod = 1;
        if (@keep) {
          my $line = 'attribute [local implicit_reducible]'; my @lines;
          push @keep, 'in' if $in;
          for my $t (@keep) {
            if (length($line) + 1 + length($t) > 100) { push @lines, $line; $line = "  $t" }
            else { $line .= " $t" }
          }
          push @lines, $line; push @out, map { "$_\n" } @lines;
        }
        $i = $j - 1; next;
      }
    }
    push @out, $l[$i];
  }
  next unless $mod; $changed++;
  open $h, '>:encoding(UTF-8)', $f or die; print $h @out; close $h;
}
print "changed $changed files\n";
