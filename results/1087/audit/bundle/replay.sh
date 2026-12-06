#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
audit_cpu=$(awk '$1=="Cpus_allowed_list:" {sub(/[-,].*/, "", $2); print $2}' /proc/self/status)
exec nice -n 15 taskset -c "$audit_cpu" timeout -k 2s 160s prlimit \
  --as=5905580032 --cpu=160 lake env lean -j1 -DElab.async=false SixBoxes1087.lean
