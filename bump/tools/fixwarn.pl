#!/usr/bin/env perl
# Apply the `[apply] Instead, use `.name`` suggestions of the numericProjections linter.
# Usage: perl bump/tools/fixwarn.pl build.log [FILE...]   (run from the repository root)
# The warning column points at the digit after the dot; edits are applied right-to-left per line.
use strict; use warnings; use utf8; use Cwd qw(getcwd);
binmode STDOUT, ':encoding(UTF-8)';
my (%edits, $cur);
# Optional: `fixwarn.pl LOG FILE...` only edits the listed files (lake lean replays the warnings
# of rebuilt imports too).
my $log = shift; my %only = map { (my $x = $_) =~ s{^\./}{}; $x => 1 } @ARGV; @ARGV = ($log);
while (<>) {
  if (/^(?:warning: )?(\S+?\.lean):(\d+):(\d+):(?: warning:)? Numeric projections are disallowed/) { $cur = [$1, $2, $3]; next }
  if ($cur && /^\s*\[apply\] Instead, use `\.([^`]+)`/) { my $name = $1;
    my ($f, $l, $c) = @$cur; (my $rel = $f) =~ s{^\Q@{[getcwd()]}\E/}{}; if (%only && !$only{$rel}) { undef $cur; next } $edits{$f}{"$l:$c"} = [$l, $c, $name]; undef $cur; next }
  undef $cur if /^(\S+\.lean:\d+:\d+: |warning|error|✔|⚠|✖)/;
}
my ($ok, $bad) = (0, 0);
for my $f (sort keys %edits) {
  open my $in, '<:encoding(UTF-8)', $f or do { warn "missing $f\n"; next };
  my @lines = <$in>; close $in;
  for my $e (sort { $b->[0] <=> $a->[0] or $b->[1] <=> $a->[1] } values %{$edits{$f}}) {
    my ($l, $c, $name) = @$e; my $s = \$lines[$l - 1];
    if (substr($$s, $c - 1, 1) eq '.' && substr($$s, $c) =~ /^(\d+)/) {
      my $n = length $1; substr($$s, $c, $n) = $name;
      # `congr($h.1)` antiquotations: `$h.val` does not parse, write `($h).val`
      if (substr($$s, 0, $c - 1) =~ /(\$[A-Za-z_][\w']*)$/) {
        my $p = $c - 1 - length $1; substr($$s, $p, length($1)) = "($1)" }
      $ok++;
    } else { warn "skip $f:$l:$c\n"; $bad++ }
  }
  open my $out, '>:encoding(UTF-8)', $f or die; print $out @lines; close $out;
}
print "applied $ok, skipped $bad\n";
