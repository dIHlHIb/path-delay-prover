"""Compatibility entry point for the serial check of every Lean source."""
import os
from pathlib import Path

if __name__ == "__main__":
    os.execlp("sh", "sh", str(Path(__file__).resolve().parent.parent / "check.sh"))
