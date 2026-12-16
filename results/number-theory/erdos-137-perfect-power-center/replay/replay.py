#!/usr/bin/env python3
"""Unified entry point for the Erdős #137 computational certificate."""
from pathlib import Path
from runpy import run_path
from sys import argv,path
root=Path(__file__).resolve().parent
path.insert(0,str(root/'scripts'))
if len(argv)<2:
    print('Usage: python3 replay.py verify [receipt-dir] | smoke | direct | lattices | all')
    raise SystemExit(2)
if argv[1]=='verify':
    argv.pop(1)
    run_path(str(root/'scripts'/'verify.py'),run_name='__main__')
else:
    run_path(str(root/'scripts'/'run.py'),run_name='__main__')
