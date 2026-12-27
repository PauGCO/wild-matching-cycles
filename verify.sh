#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 checks/boundary.py
python3 checks/test_boundary.py
python3 checks/build.py
