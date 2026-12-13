"""Check the actual Lean output and reject unexplained dependencies."""
import pathlib,re,sys
s=pathlib.Path(sys.argv[1]).read_text()
requested=re.findall(r'^#print axioms (\S+)', pathlib.Path('Check.lean').read_text(), re.M)
hits=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
deps={k.strip() for _,l in hits for k in l.split(',') if k.strip()}
if len(requested)!=len(hits) or set(requested)!={name for name,_ in hits}:
 raise SystemExit('Missing axiom report or name mismatch')
if not deps <= {'propext','Classical.choice','Quot.sound'}:raise SystemExit('Unexpected axioms: '+str(deps))
for p in [*pathlib.Path('UnitDistance').glob('*.lean'),pathlib.Path('UnitDistance.lean'),pathlib.Path('Check.lean')]:
 if re.search(r'\b(sorry|sorryAx|admit|axiom|axioms?Decl|unsafe|partial|native_decide)\b',p.read_text()):raise SystemExit('Review source: '+str(p))
print(len(hits),'dependency reports verified.',sorted(deps))

# Require a distinct report for every explicitly named theorem in the project.
# Kernel replay independently handles generated declarations and imported names.
named = set()
for p in sorted(pathlib.Path("UnitDistance").glob("*.lean")):
    ns = []
    for line in p.read_text().splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        if line.startswith("end ") and ns and line.split()[1] == ns[-1]:
            ns.pop()
        match = re.match(r"(?:theorem|lemma) ([^ :({]+)", line)
        if match:
            named.add(".".join(ns + [match[1]]))
if len(set(requested)) != len(requested):
    raise SystemExit("Duplicate axiom requests")
if missing := sorted(named.difference(requested)):
    raise SystemExit("Missing named declarations: " + str(missing))
print(len(named), "explicit theorems covered plus", len(requested) - len(named), "other declarations.")

