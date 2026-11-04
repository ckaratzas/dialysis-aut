#!/bin/bash
# Build the jar and pack the paper-3 families + class-2 run into build/g2plus-xeon.tar.gz (jar, runners, the class-2
# generator, the graphs of the five families, README). Unpack on the server and run ./run_g2plus.sh (README).
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd); cd "$R"
scripts/run_gradle.sh paperJar -q
S=build/g2plus-xeon; rm -rf "${S:?}"; mkdir -p "$S/graphs"
cp build/libs/dialysis-paper3.jar "$S/"
cp scripts/xeon/g2plus/{run_g2plus.sh,README.md} scripts/xeon/stress/{run_stress.sh,gen_class2_stress.py} "$S/"
for fam in chh pg pp sts latin-sw; do cp -r "graphs/$fam" "$S/graphs/"; done
chmod +x "$S"/*.sh
git rev-parse HEAD > "$S/commit.txt"; git status --porcelain -- src scripts >> "$S/commit.txt" || true
( cd "$S" && sha256sum dialysis-paper3.jar > jar.sha256 )
tar -C build -czf build/g2plus-xeon.tar.gz g2plus-xeon
echo "built build/g2plus-xeon.tar.gz ($(du -h build/g2plus-xeon.tar.gz | cut -f1))"
