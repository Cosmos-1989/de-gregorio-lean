#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Retrieve only the pinned transitive closure of the imports in this project.
export MATHLIB_NO_CACHE_ON_UPDATE=1
awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}
     $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' ./*.lean DeGregorio/*.lean \
  | LC_ALL=C sort -u | xargs lake exe cache get
