#!/usr/bin/env python3
"""Fail if any tracked text file contains CJK characters. The repository is English-only."""
import re
import subprocess
import sys

RANGES = [(0x3000, 0x30FF), (0x3400, 0x9FFF), (0xF900, 0xFAFF), (0xFF00, 0xFFEF)]
CJK = re.compile("[" + "".join(f"{chr(a)}-{chr(b)}" for a, b in RANGES) + "]")
SKIP = (".pdf", ".png", ".jpg", ".jpeg", ".gif", ".zip")

bad = []
for path in subprocess.check_output(["git", "ls-files"], text=True).split("\n"):
    if not path or path.endswith(SKIP):
        continue
    with open(path, encoding="utf-8", errors="replace") as fh:
        for n, line in enumerate(fh, 1):
            if CJK.search(line):
                bad.append(f"{path}:{n}: {line.strip()[:80]}")
if bad:
    print("Non-English (CJK) text found; the repository is English-only:")
    print("\n".join(bad))
    sys.exit(1)
print("english-only check passed")
