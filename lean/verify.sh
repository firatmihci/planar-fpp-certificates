#!/usr/bin/env bash
# Rebuild from sources. Optional replay with other proof checkers.
set -euo pipefail
cd "$(dirname "$0")"
mathlib="${MATHLIB_DIR:?Please set MATHLIB_DIR to an absolute path to a built Mathlib v4.36.0 checkout}"
if [[ ! -f "$mathlib/Mathlib.lean" ]]; then
  echo "Set MATHLIB_DIR to a mathlib4 v4.36.0 checkout. See README.md." >&2
  exit 1
fi
build=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$build"' EXIT
lean --version
echo "Mathlib $(git -C "$mathlib" rev-parse HEAD)"
[[ "$(git -C "$mathlib" rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
unset LEAN_PATH
deps=$(cd "$mathlib" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$deps"
for f in Bounds LastVisit Rare Crossing Independent Grid Local Lattice OneBox Shape Net Criterion Catalogue Bridge Moment Box Transfer Truncation Simple Upper Vertices Refined Coupling Classes Products CompactLaw Quantile Mesh Rounding Tables Density Passage Fans Ray Routes Short Directions Recognition Plane UnitBall Classical All BallAudit RegionAudit; do
  echo "Checking $f.lean"
  lean -DwarningAsError=true -o "$build/$f.olean" "$f.lean"
done
if [[ "${1:-}" == "--independent" ]]; then
  cp nanoda.json "$build/"
  leanexport RegionAudit -- PolygonTests.Grid.region_iff_test > "$build/export.ndjson"
  (
    cd "$build"
    echo "Checking exported declarations"
    leanchecker --from-export export.ndjson
    leanchecker-paranoid --from-export export.ndjson
    nanoda_bin nanoda.json
  )
fi
echo "Verification complete."
