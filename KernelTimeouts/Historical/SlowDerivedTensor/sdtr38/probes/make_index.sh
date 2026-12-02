#!/usr/bin/env bash
set -euo pipefail
cd "$HOME/sdt-r38/captures"
{
  printf '# Round 38 Stage A capture index\n\n'
  printf '**[RAW, COMPILED, REPLAY, RECONSTRUCTED]** Each linked file is a complete `Lean.Expr.repr` capture. Stage A specifies which expressions are original declarations, separately checked Types, or compiled-body substitutions.\n\n'
  printf '| Evidence | Complete Expr capture |\n|---|---|\n'
  for f in r38-*.raw.zst; do
    case "$f" in
      r38-direct-inferred-*|r38-source-checked-type.raw.zst) evidence='[REPLAY]' ;;
      r38-direct-type.raw.zst|r38-direct-stored-*|r38-direct-binder-*|r38-direct-proposition-*|r38-direct-opened-proposition.raw.zst) evidence='[RAW]' ;;
      r38-*-decl-type.raw.zst|r38-*-decl-value.raw.zst|r38-adapter-type.raw.zst|r38-adapter-value.raw.zst|r38-bridge-type.raw.zst|r38-bridge-value.raw.zst|r38-canonical-*.raw.zst|r38-shortcut-*.raw.zst|r38-target-*.raw.zst|r38-mc-d*.raw.zst|r38-field-type.raw.zst|r38-field-value.raw.zst|r38-direct-value.raw.zst) evidence='[COMPILED]' ;;
      *) evidence='[RECONSTRUCTED]' ;;
    esac
    printf '| %s | [%s](data/%s) |\n' "$evidence" "${f%.raw.zst}" "$f"
  done
} > "$HOME/sdt-r38/CAPTURE-INDEX.md"
