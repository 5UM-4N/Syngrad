#!/usr/bin/env bash
# Run the historical baselines and the current bounded audit model in isolation.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
jar="$tmp/tla2tools.jar"
if [[ -n "${TLA2TOOLS_JAR:-}" ]]; then
  cp "$TLA2TOOLS_JAR" "$jar"
else
  curl -fsSL --retry 3 https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar -o "$jar"
fi
echo "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88  $jar" | sha256sum --check
cp "$root"/docs/evidence/2026-11-12/{AuditLifecycle.tla,CollateralLifecycle.tla,spec52.cfg,collateral.cfg} "$tmp/"
cp "$root"/formal/tla/{Spec54.tla,Spec54.cfg} "$tmp/"
cd "$tmp"
check_model() {
  java -Xmx512m -XX:+UseParallelGC -cp "$jar" tlc2.TLC -workers 1 -config "$1" "$2"
}
check_model spec52.cfg AuditLifecycle.tla
check_model collateral.cfg CollateralLifecycle.tla
check_model Spec54.cfg Spec54.tla
