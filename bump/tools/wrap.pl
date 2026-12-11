#!/usr/bin/env perl
# Re-wrap lines longer than 100 characters that a mechanical edit lengthened.
# Usage: perl bump/tools/wrap.pl FILE...   Only lines changed relative to `git diff HEAD` are wrapped
# (pass --all to wrap every long line). Breaks at the last safe space before column 100 and indents the
# continuation by 4 more spaces than the line's own indentation.
use strict; use warnings; use utf8;
binmode STDOUT, ':encoding(UTF-8)';
my $all = 0; @ARGV = grep { $_ eq '--all' ? ($all = 1, 0) : 1 } @ARGV;
my $n = 0;
for my $f (@ARGV) {
  my %changed;
  unless ($all) {
    my $l; for (`git diff -U0 HEAD -- '$f'`) {
      if (/^\@\@ -\S+ \+(\d+)(?:,(\d+))? \@\@/) { my $c = $2 // 1; $changed{$_} = 1 for $1 .. $1 + $c - 1 } }
  }
  open my $in, '<:encoding(UTF-8)', $f or next; my @lines = <$in>; close $in;
  my @out; my $i = 0; my $instr = 0;
  for my $line (@lines) {
    $i++;
    my $s = $line; chomp $s;
    while (length($s) > 100 && ($all || $changed{$i}) && $s !~ /^\s*--/ && $s !~ /"/) {
      my ($ind) = $s =~ /^( *)/; my $min = length($ind) + 8;
      my $head = substr($s, 0, 101); my $pos = -1;
      # last space at column <= 100 not inside a line comment
      my $cpos = index($s, '--'); 
      for (my $k = 100; $k > $min; $k--) {
        next unless substr($head, $k, 1) eq ' ';
        next if $cpos >= 0 && $k > $cpos;
        my $left = substr($s, 0, $k); my $right = substr($s, $k + 1);
        next if $left =~ /(^|\s)(·|<;>|=>|↦|:=|by|fun|at|with|\|)$/ && $right eq '';
        next if $right =~ /^(:=|\||·)/; next if $left =~ /^\s*(·|\|)$/;
        $pos = $k; last;
      }
      last if $pos < 0;
      push @out, substr($s, 0, $pos) . "\n";
      $s = (' ' x (length($ind) + 4)) . substr($s, $pos + 1); $n++;
    }
    push @out, "$s\n";
  }
  open my $o, '>:encoding(UTF-8)', $f or die; print $o @out; close $o;
}
print "wrapped $n lines\n";
