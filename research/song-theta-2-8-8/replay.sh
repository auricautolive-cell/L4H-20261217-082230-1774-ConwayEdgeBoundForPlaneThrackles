#!/bin/sh
set -eu

build_only=false
if [ "${1:-}" = --build-only ]; then
  build_only=true
  shift
fi
if [ "$#" -ne 3 ]; then
  printf '%s\n' 'Usage: sh replay.sh [--build-only] ABSOLUTE_LAKE_WORKSPACE ABSOLUTE_CTC_CHECKOUT ABSOLUTE_CERTIFICATE_DIRECTORY' >&2
  exit 2
fi

workspace=$1
ctc=$2
certificates=$3
source_dir=$(cd "$(dirname "$0")" && pwd)

expected_revision=80fed7267f0df626ac98b610164c63117e195310
test "$(git -C "$ctc" rev-parse HEAD)" = "$expected_revision"
test "$(git -C "$workspace/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679

if [ "$build_only" = false ]; then
  for part in 0 1a 1b 2a 2b 3a 3b; do
    for ext in cnf lrat; do
      kind=$(printf '%s' "$ext" | tr '[:lower:]' '[:upper:]')
      expected=$(awk -v part="$part" -v kind="$kind" '$1 == part && $2 == kind {print $3}' \
        "$source_dir/appendix-a-sha256.txt")
      printf '%s  %s\n' "$expected" "$certificates/theta_2_8_8_rot1_sb_b$part.$ext" | shasum -a 256 -c -
    done
  done
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/song-theta-2-8-8.XXXXXX")
trap 'rm -rf "$work"' EXIT
git -C "$ctc" archive --output="$work/ctc.tar" "$expected_revision" lean/formula
tar -xf "$work/ctc.tar" -C "$work"
author_dir="$work/lean/formula"
git -C "$author_dir" apply --unidiff-zero "$source_dir/lean-4.35.0.patch"

build="$work/build"
mkdir -p "$build/ThrackleFormula"
export LEAN_PATH="$build"
cd "$workspace"
for module in Expr IntExpr Graphs Conditions Spec Correct Cnf Theorem Stream; do
  lake env lean --root="$author_dir" --trust=0 \
    -o "$build/ThrackleFormula/$module.olean" "$author_dir/ThrackleFormula/$module.lean"
done
lake env lean --root="$author_dir" --trust=0 -DwarningAsError=true \
  -o "$build/StreamCheck.olean" "$author_dir/StreamCheck.lean"

for module in CutBoundaryParity CutPairParity CutPathParity CutPathEdgeCrossing CutPathBoundary \
    FigureEightCutParity N17FigureEightRotations K2CycleParity DumbbellOddRings N17OddDumbbells \
    ThetaCutBoundary ThetaCutParity N17ThetaShortEdge ThetaCutVertices ThetaCutEdges \
    ThetaCutRotation N17ThetaSubdivided N17ThetaParityCoverage N17ParityReduction \
    CutBoundaryRotation PatternReorientation CutReorientation TriangleReorientation \
    N17DumbbellReflection N17DumbbellTransport PatternMirror SongThetaSymmetries SongThetaMirror \
    ValidPatternData BoundedPatternReorientation BoundedCutReorientation BoundedTriangleReorientation \
    SongThetaReverse SongThetaOrbit SongThetaFormula SongThetaLexProof SongThetaFormulaProof \
    SongThetaBranches N17AfterSong ReplaySongTheta; do
  lake env lean --root="$source_dir" --trust=0 -DwarningAsError=true \
    -o "$build/$module.olean" "$source_dir/$module.lean"
done

if [ "$build_only" = false ]; then
  SONG_CERTIFICATE_DIR="$certificates" lake env lean --trust=0 -DwarningAsError=true \
    "$source_dir/RunSongTheta.lean"
fi
