# Lean sources

The main statement is `PolygonTests.Grid.region_iff_test` in [RegionAudit.lean](RegionAudit.lean). The explicit input `CoxDurrett` is defined in [Classical.lean](Classical.lean). The base theorem is a parameter of the result, so inspecting the axiom list alone does not show it.

Run `bash lean/verify.sh` from the repository root after setting `MATHLIB_DIR`. The [reproduction guide](../README.md#reproduction) lists versions and optional replay tools.
