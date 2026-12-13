#!/usr/bin/env bash
# Regenerate from the repository root. pip needs --find-links for Dependabot.
# uv needs the CPU simple index so its torch pins include wheel digests.
set -euo pipefail
cd "$(dirname "$0")/.."
minor="$(cat docker/.python-version)"
input=docker/requirements.compute-cpu.in
lock=docker/requirements.compute-cpu.lock
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
grep -Fxq -- '--find-links https://download.pytorch.org/whl/cpu/torch/' "$input"
grep -v '^--find-links https://download.pytorch.org/whl/cpu/torch/$' "$input" |
  uv pip compile - --python-version "$minor" --python-platform x86_64-unknown-linux-gnu \
    --only-binary :all: --torch-backend cpu --generate-hashes --no-header \
    --no-annotate --output-file "$tmp/compute.lock" > /dev/null
# Require a hash for every pinned package, including direct links.
awk '/^[^ #]/ {if (entry && !hashed) exit 1; entry=1; hashed=0}
     /--hash=sha256:/ {hashed=1}
     END {if (!entry || !hashed) exit 1}' "$tmp/compute.lock"
{
  echo '# Regenerate on Linux with bash scripts/lock_compute_cpu.sh'
  cat "$tmp/compute.lock"
} > "$lock"
