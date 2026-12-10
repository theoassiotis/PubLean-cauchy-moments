#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$(pwd -P)"
toolchain="$(realpath "${1:?Pass the installed Lean 4.35.0 toolchain directory}")"
log_dir="$(realpath -m "${2:-$root/.lake/release-verification/comparator}")"
mkdir -p "$log_dir"
export PATH="$toolchain/bin:$PATH"
export LEAN_NUM_THREADS=3
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$root/.lake/verification-cache}"
mkdir -p "$XDG_CACHE_HOME"

version="$(lake env lean --version)"
printf '%s\n' "$version" | tee "$log_dir/toolchain.log"
[[ "$version" == *"commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
if [[ "${CAUCHY_FETCH_CACHE:-0}" == 1 ]]; then
  mapfile -t modules < <(rg --no-filename '^(public )?import Mathlib\.' \
    CauchyMoments CauchyMoments.lean comparators verification/Check.lean | awk '{print $NF}' | sort -u)
  lake exe cache get "${modules[@]}" 2>&1 | tee "$log_dir/cache.log"
fi
python3 verification/check.py | tee "$log_dir/source-snapshot.log"
lake build 2>&1 | tee "$log_dir/build.log"

# Linux PID and user namespaces must be available inside the outer container
# for Lake's own Bubblewrap sandbox. Only this checkout and toolchain are
# mounted, and only this checkout's .lake can be written.
image="cauchy-comparator-lean435-$(id -u)-$$"
docker build --tag "$image" --file comparators/Dockerfile comparators \
  2>&1 | tee "$log_dir/container-build.log"
cpus="$(python3 -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[:3])))')"
container=(docker run --rm --network none --cap-drop ALL --read-only
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined
  --security-opt systempaths=unconfined --cpuset-cpus "$cpus"
  --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,exec
  --mount "type=bind,src=$root,dst=/project,readonly"
  --mount "type=bind,src=$root/.lake,dst=/project/.lake"
  --mount "type=bind,src=$toolchain,dst=/lean,readonly"
  --workdir /project --env PATH=/lean/bin:/usr/bin:/bin --env HOME=/tmp "$image")
"${container[@]}" dpkg-query -W bubblewrap git libc6 | tee "$log_dir/container-versions.log"
status=0
"${container[@]}" lake comparator --config comparators/comparator.json \
  2>&1 | tee "$log_dir/comparator.log" || status=$?
printf 'lake comparator exit status: %s\n' "$status" | tee "$log_dir/exit-status.log"
exit "$status"
