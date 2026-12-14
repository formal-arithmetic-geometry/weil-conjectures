#!/usr/bin/env perl
# Classify the WeilConjectures warnings of lake build logs by linter.
# Usage: perl bump/tools/warnkinds.pl [-f] LOG...   (later logs win per file, as in mergewarn.pl)
# Prints "kind<TAB>warnings<TAB>files"; with -f prints "kind<TAB>file<TAB>count" lines instead.
use strict; use warnings;
my $perfile = @ARGV && $ARGV[0] eq '-f' ? shift : 0;
my %w;   # file -> list of kinds (from the last log mentioning the file)
for my $log (@ARGV) {
  open my $h, '<', $log or die; my (%b, $cur, $kind);
  my $flush = sub { push @{$b{$cur}}, $kind // 'other' if defined $cur; undef $cur; undef $kind };
  while (my $l = <$h>) {
    if ($l =~ /^(warning|error): (WeilConjectures\/\S+?\.lean):\d+:\d+: (.*)/) {
      $flush->(); next if $1 eq 'error'; $cur = $2; my $m = $3;
      $kind = $m =~ /has been deprecated/ ? 'linter.deprecated'
        : $m =~ /^Numeric projections/ ? 'linter.style.numericProjections'
        : $m =~ /lines of code, exceeding/ ? 'linter.longDeclaration' : undef;
      next }
    if (defined $cur && !defined $kind && $l =~ /disabled with `set_option (\S+) false`/) { $kind = $1 }
    if ($l =~ /^(✔|⚠|✖|info:|trace:|Build|Some required|EXIT=|error:|warning:)/) { $flush->() }
  }
  $flush->();
  delete @w{keys %b}; $w{$_} = $b{$_} for keys %b;
}
my (%n, %f);
for my $file (keys %w) { my %seen; for (@{$w{$file}}) { $n{$_}++; $f{$_}{$file}++ } }
if ($perfile) { for my $k (sort keys %f) { print "$k\t$_\t$f{$k}{$_}\n" for sort keys %{$f{$k}} } exit }
printf "%s\t%d\t%d\n", $_, $n{$_}, scalar keys %{$f{$_}} for sort { $n{$b} <=> $n{$a} } keys %n;
