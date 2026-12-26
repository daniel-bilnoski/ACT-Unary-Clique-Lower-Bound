#!/usr/bin/env bash
# Replay the archived proof terms in a fresh kernel environment.
set -euo pipefail
cd "$(dirname "$0")"
toolchain=$(cat lean-toolchain)
if command -v leanchecker >/dev/null && lean --version 2>/dev/null | grep -q f0762daa887268d43a6198ba4c4eed7f8e3ad59b; then
  bindir=$(lean --print-prefix)/bin
elif command -v elan >/dev/null; then
  elan toolchain install "$toolchain"
  bindir=$(elan run "$toolchain" lean --print-prefix)/bin
else
  echo "Install elan or add the bin directory of $toolchain to PATH." >&2
  exit 1
fi
"$bindir/lean" --version | grep f0762daa887268d43a6198ba4c4eed7f8e3ad59b
if command -v sha256sum >/dev/null; then
  sha256sum -c SHA256SUMS
elif command -v shasum >/dev/null; then
  shasum -a 256 -c SHA256SUMS
fi
python3 audit_export.py proof.export
"$bindir/leanchecker" --from-export proof.export
