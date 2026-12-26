#!/usr/bin/env python3
"""Check theorem names and axiom records in a Lean 4.38 export.
The separate leanchecker invocation checks the actual proof terms.
"""
import json
import sys

targets = {
    'ACT.worst_case_unary_clique',
    'ACT.power_range',
    'ACT.unary_clique_lower_bound',
    'ACT.graph_reduction',
    'Cslib.CryptoNotes.MonotoneMatching.exists_hard_graph',
}
names = {0: ''}
axioms = []
found = set()
count = 0
with open(sys.argv[1], 'rb') as stream:
    meta = json.loads(next(stream))['meta']
    if meta['lean']['githash'] != 'f0762daa887268d43a6198ba4c4eed7f8e3ad59b':
        raise SystemExit('Unexpected Lean version')
    for line in stream:
        if line.startswith(b'{"in":'):
            row = json.loads(line)
            info = row.get('str') or row['num']
            parent = names[info['pre']]
            suffix = info['str'] if 'str' in info else str(info['i'])
            names[row['in']] = parent + '.' + suffix if parent else suffix
        elif line.startswith(b'{"axiom":'):
            axioms.append(names[json.loads(line)['axiom']['name']])
        elif line.startswith(b'{"thm":'):
            row = json.loads(line)['thm']
            count += 1
            name = names[row['name']]
            if name in targets and 'value' in row:
                found.add(name)
if found != targets:
    raise SystemExit('Missing theorems: ' + str(targets - found))
if sorted(axioms) != ['Classical.choice', 'Quot.sound', 'propext']:
    raise SystemExit('Unexpected axioms: ' + str(axioms))
print('Theorem records', count)
for target in sorted(found):
    print('Found theorem with proof term', target)
print('Axiom records', sorted(axioms))
