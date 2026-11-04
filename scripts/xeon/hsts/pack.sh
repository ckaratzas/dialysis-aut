#!/bin/bash
# Build the jar and pack the paper-3 hidden-STS run into build/hsts-xeon.tar.gz (jar, run_hsts.sh, README, instances).
# Unpack on the server and run ./run_hsts.sh inside the unpacked hsts/ folder (README).
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd); cd "$R"
scripts/run_gradle.sh paperJar -q
S=build/hsts-pack/hsts; rm -rf "${S:?}"; mkdir -p "$S"
cp build/libs/dialysis-paper3.jar scripts/xeon/hsts/{run_hsts.sh,README.md} "$S/"; cp -r scripts/xeon/hsts/inst "$S/"
chmod +x "$S"/*.sh
git rev-parse HEAD > "$S/commit.txt"; git status --porcelain -- src scripts >> "$S/commit.txt" || true
( cd "$S" && sha256sum dialysis-paper3.jar > jar.sha256 )
tar -C build/hsts-pack -czf build/hsts-xeon.tar.gz hsts
echo "built build/hsts-xeon.tar.gz ($(du -h build/hsts-xeon.tar.gz | cut -f1))"
