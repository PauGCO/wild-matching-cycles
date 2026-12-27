#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 checks/fourteen.py >&2
python3 checks/verify_release.py | python3 checks/audit.py --stdin
