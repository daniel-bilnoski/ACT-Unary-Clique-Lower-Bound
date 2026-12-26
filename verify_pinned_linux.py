#!/usr/bin/env python3
"""Reproduce the archive-based build on x86-64 Linux.

Prerequisites: Python 3.11+, Bash, curl, GNU tar, zstd, git, and internet access.
Run from any directory. Keep the proof and verification scripts in this directory.
The working directory is new, is printed at startup and is retained.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess as sp
import tarfile
import tempfile

PIN = 'f2d8ff830bedb44659aa33ccdc7fd2be63b6feff'
MODULE = 'CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.LowerBound'
HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'WorstCaseUnaryClique.lean'
ROOT = Path(tempfile.mkdtemp(prefix='unary-clique-')).resolve()
FRONT = ROOT / 'frontier'
DEPS = FRONT / '.lake/packages'
print('Working directory', ROOT, flush=True)
os.environ.update(HOME=str(ROOT / 'home'), TMPDIR=str(ROOT / 'tmp'),
                  PATH=f"{ROOT}/toolchain/bin:{os.environ['PATH']}",
                  LEAN_NUM_THREADS='6', XDG_CACHE_HOME=str(ROOT / 'home/.cache'),
                  LAKE_CACHE_DIR=str(ROOT / 'home/.cache/lake'))
for name in ('home/.cache/lake', 'tmp', 'toolchain'):
    (ROOT / name).mkdir(parents=True)


def run(*args, cwd=FRONT):
    sp.run(args, cwd=cwd, check=True)


def source_archive(name, repo, revision, dst):
    archive = ROOT / (name + '.tar.gz')
    url = f'https://codeload.github.com/{repo}/tar.gz/{revision}'
    run('curl', '--retry', '2', '-fsSL', url, '-o', archive, cwd=ROOT)
    with tarfile.open(archive) as tar:
        if tar.pax_headers.get('comment') != revision:
            raise RuntimeError(f'Unexpected revision for {name}')
    with archive.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    print(name, 'git:', revision, 'sha256:', digest, flush=True)
    dst.mkdir(parents=True)
    run('tar', '-xzf', archive, '--strip-components=1', '-C', dst, cwd=ROOT)


source_archive('frontier', 'cslib-community/cslib-frontier', PIN, FRONT)
if (FRONT / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.38.0-rc2':
    raise RuntimeError('Unexpected toolchain')
url = ('https://github.com/leanprover/lean4/releases/download/v4.38.0-rc2/'
       'lean-4.38.0-rc2-linux.tar.zst')
run('curl', '--retry', '2', '-fsSL', url, '-o', ROOT / 'lean.tar.zst')
run('tar', '-I', 'zstd', '-xf', ROOT / 'lean.tar.zst', '--strip-components=1',
    '-C', ROOT / 'toolchain')
(ROOT / 'lean.tar.zst').unlink()
version = sp.check_output(['lean', '--version'], text=True, cwd=FRONT)
if 'f0762daa887268d43a6198ba4c4eed7f8e3ad59b' not in version:
    raise RuntimeError('Unexpected Lean release')
print(version, flush=True)

manifest = FRONT / 'lake-manifest.json'
original = manifest.read_bytes()
data = json.loads(original)
for pkg in data['packages']:
    if not pkg['url'].startswith('https://github.com/') or pkg['subDir']:
        raise RuntimeError(f'Unexpected dependency {pkg["name"]}')
    folder = DEPS / pkg['name']
    source_archive(pkg['name'], pkg['url'][len('https://github.com/'):], pkg['rev'], folder)
    for key in ('url', 'rev', 'subDir', 'inputRev'):
        del pkg[key]
    pkg.update(type='path', dir=str(folder.relative_to(FRONT)))
paths = json.dumps(data).encode()
manifest.write_bytes(paths)

# Find Mathlib imports from just the local source closure of the target module.
local, mathlib = set(), set()


def imports(module):
    if module.startswith('Mathlib.'):
        mathlib.add(module)
        return
    if module in local:
        return
    for folder in (FRONT, DEPS / 'cslib'):
        file = folder / (module.replace('.', '/') + '.lean')
        if file.exists():
            local.add(module)
            pattern = r'^(?:(?:public|meta|private|all) )*import (?:all )?([A-Za-z0-9_.]+)'
            for dep in re.findall(pattern, file.read_text(), re.M):
                imports(dep)
            return


imports(MODULE)
for dep in re.findall(r'^import ([A-Za-z0-9_.]+)', SOURCE.read_text(), re.M):
    imports(dep)
print(len(local), 'local modules,', len(mathlib), 'direct Mathlib imports', flush=True)
run('lake', 'build', 'cache:exe')
os.environ['LEAN_SRC_PATH'] = sp.check_output(
    ['lake', 'env', 'printenv', 'LEAN_SRC_PATH'], cwd=FRONT, text=True).strip()
# Mathlib checks the original git revisions, even though sources were obtained via archives.
manifest.write_bytes(original)
try:
    run(DEPS / 'mathlib/.lake/build/bin/cache', 'get', *sorted(mathlib))
finally:
    manifest.write_bytes(paths)
    del os.environ['LEAN_SRC_PATH']
run('lake', 'build', MODULE)
run('bash', HERE / 'verify.sh', FRONT)
