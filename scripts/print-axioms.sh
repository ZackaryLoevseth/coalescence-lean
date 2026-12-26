#!/usr/bin/env bash
# Prints the axioms that the main statements and the theorems of the library rest on.
set -euo pipefail
cd "$(dirname "$0")/.."
{
  printf 'import Solution\n'
  sed -e '/^#/d' -e '/^$/d' -e 's/^/#print axioms /' scripts/theorems.txt
} | lake env lean --stdin
