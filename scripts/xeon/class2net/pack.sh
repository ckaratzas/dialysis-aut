#!/bin/bash
# Laptop side: pack the class-2 net rerun into build/class2net-xeon.tar.gz (jar, the runners, the generator,
# the GAP and tau scripts). Builds the jar first; run it only when no other JVM is running.
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd); cd "$R"
S=build/class2net-xeon; rm -rf "${S:?}"; mkdir -p "$S"
scripts/run_gradle.sh paperJar -q
cp build/libs/dialysis-paper3.jar "$S/"
cp scripts/xeon/class2net/{run_class2net.sh,README.md} scripts/xeon/stress/{run_stress.sh,gen_class2_stress.py,aut_group_gap.py} \
   scripts/xeon/g2plus/class2_tau.py "$S/"
chmod +x "$S"/*.sh
git rev-parse HEAD > "$S/commit.txt"; git status --porcelain -- src scripts >> "$S/commit.txt" || true
( cd "$S" && sha256sum dialysis-paper3.jar > jar.sha256 )
tar -C build -czf build/class2net-xeon.tar.gz class2net-xeon
echo "built build/class2net-xeon.tar.gz ($(du -h build/class2net-xeon.tar.gz | cut -f1))"
