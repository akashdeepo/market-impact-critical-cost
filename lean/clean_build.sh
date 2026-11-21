#!/usr/bin/env bash
# Clean build of the Lean project with a complete log.
# Usage (Git Bash, from this folder):  bash clean_build.sh
#
# Writes BUILD_LOG.txt: versions, a scan of the sources, the SHA-256 hash of every source and
# configuration file (so that the log is tied to exact sources), removal of this project's own build
# output, `lake exe cache get` (Mathlib's prebuilt files), the full `lake build` output including
# the axioms printed for every theorem, and the exit code.
#
# Note: `lake clean` is deliberately not used. It also deletes Mathlib's prebuilt files, after
# which `lake build` recompiles Mathlib from source, which takes hours.
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
L=BUILD_LOG.txt
{
  echo "Clean build of the Lean project ProjAlphaLean"
  echo "Started:  $(date -u +'%Y-%m-%d %H:%M:%S UTC')"
  echo "Host OS:  $(uname -s) $(uname -r)"
  echo
  echo '$ lean --version';  lean --version
  echo '$ lake --version';  lake --version
  echo '$ cat lean-toolchain';  cat lean-toolchain
  echo
  echo '$ mathlib entry of lake-manifest.json'
  grep -B2 -A12 '"name": "mathlib"' lake-manifest.json | grep -E '"(name|url|rev|inputRev|type)"'
  echo
  echo '$ cat ProjAlphaLean.lean   (the target modules)';  cat ProjAlphaLean.lean
  echo
  echo "\$ grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide' ProjAlphaLean/*.lean   (no output = none)"
  grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide' ProjAlphaLean/*.lean
  echo "(end of source scan)"
  echo
  echo '$ sha256 of every source file and of the files that pin the toolchain and the dependencies'
  echo '  (computed after normalising line endings to LF, which is how the files are stored in the'
  echo '   repository; to recompute for one file:  tr -d "\r" < FILE | sha256sum)'
  for f in lean-toolchain lakefile.toml lake-manifest.json ProjAlphaLean.lean ProjAlphaLean/*.lean; do
    printf '%s  %s\n' "$(tr -d '\r' < "$f" | sha256sum | cut -d' ' -f1)" "$f"
  done
  echo "(these hashes identify the sources that this build checked)"
  echo
  echo '$ rm -rf .lake/build   (removes all build output of this project, so every module is recompiled)'
  rm -rf .lake/build
  echo '$ lake exe cache get   (Mathlib prebuilt files for the pinned commit)'
  lake exe cache get 2>&1 | tr '\r' '\n' | grep -v -E '^Downloaded: |^Decompressing|^\s*$' | tail -8
  echo
  echo '$ lake build'
  lake build 2>&1
  code=$?
  echo
  echo "exit code of lake build: $code"
  echo "Finished: $(date -u +'%Y-%m-%d %H:%M:%S UTC')"
} > "$L" 2>&1
tail -4 "$L"
