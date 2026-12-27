"""Cross-check compiler dependency reports, module coverage and imports.
The Lean kernel checks proofs. This script checks the packaging and recorded output.
"""
from pathlib import Path
import re, subprocess, sys
root=Path(__file__).resolve().parents[1]
src=root/'src'
records=root/'records'
modules={p.stem for p in src.glob('*.lean')}
def need(x,message):
    if not x: raise ValueError(message)
def uncomment(code):
    # Source files here have no string literals with comment delimiters.
    if '/-' not in code:return re.sub(r'--[^\n]*', '',code)
    start=0
    depth=0
    out=[]
    while start<len(code):
        if code.startswith('/-',start):
            depth+=1
            start+=2
        elif depth and code.startswith('-/',start):
            depth-=1
            start+=2
        elif not depth and code.startswith('--',start):
            end=code.find('\n',start)
            if end<0:break
            start=end
        else:
            if not depth:out.append(code[start])
            start+=1
    need(depth==0,'Unclosed block comment')
    return ''.join(out)
names=[]
for f in sorted(src.glob('*.lean')):
    code=uncomment(f.read_text())
    bad=re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|extern|implemented_by)\b',code)
    need(not bad,f'{f.name} contains {bad}')
    for mod in re.findall(r'^import\s+(\S+)',code,re.M):
        need(mod in modules or mod=='Init' or (mod=='Lean' and f.stem=='TermInput'),f'Unexpected import {mod}')
    names+=re.findall(r'^#print axioms (\S+)',code,re.M)
need(len(set(names))==len(names)==798,'Expected 798 distinct dependency reports')
print(f'{len(modules)} modules scanned. Imports limited to project modules, Init and Lean in TermInput.')
allow={'propext','Quot.sound','Classical.choice'}
expected={'WildCycles.'+s for s in names}
def check(path,modular,content=None):
    text=path.read_text() if content is None else content
    need(not re.search(r'(warning|error)(\([^)]+\))?:',text),'Diagnostic in '+path.name)
    if modular:
        need('Lean (version 4.28.0,' in text and 'All modules compiled successfully.' in text.splitlines(),'Incomplete build log')
        seen=re.findall(r'^Checking (\w+)$',text,re.M)
        need(len(seen)==len(modules) and set(seen)==modules,'Module coverage mismatch')
    found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    clean=re.findall(r"'([^']+)' does not depend on any axioms",text)
    found.extend((k,'') for k in clean)
    need({k for k,v in found}==expected and len(found)==len(expected),'Dependency list mismatch in '+path.name)
    result={k:{x.strip() for x in v.split(',') if x.strip()} for k,v in found}
    for k,v in result.items():
        need(v<=allow,f'Unexpected axiom for {k}: {v-allow}')
    for statement in (
        'WildCycles.Finish.solveWindow : RestrictedExtension',
        'WildCycles.Finish.verified : FullFormula',
        'WildCycles.Finish.extension : LocalExtension',
        'WildCycles.Finish.finite (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :',
        'FiniteBoard.Sharp s t (if s = 3 ∧ t = 3 then 5 else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3) else t + (s + 2) / 3 - 1)',
        'WildCycles.Finish.arbitrary (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :',
        'Labels.Least s t (if s = 3 ∧ t = 3 then 5 else if s = t ∧ s % 3 = 0 then 4 * ((s + 2) / 3) else t + (s + 2) / 3 - 1)',
        'WildCycles.Finish.arbitraryOrder (s t : Nat) (hs : 3 ≤ s) (ht : 3 ≤ t) :',
        'Labels.Least s t (answer (min s t) (max s t))',
        'Valid fourteenth-row witness accepted.',
        'Repeated vertex rejected by the Lean kernel.',
        'WildCycles.Finish.exact1616 : Exact 16 16 21',
        'WildCycles.Finish.throughSixteen {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (sm : s ≤ 16) : Exact s t (answer s t)',
        'WildCycles.Finish.nextRow {t : Nat} (base : Exact 17 17 22) (ht : 17 ≤ t) : Exact 17 t (answer 17 t)',
        'WildCycles.Finish.diagonal17 : Exact 17 17 22 ↔ RingTest 17 17 6',
        'WildCycles.Finish.sufficient17 (solve : Restricted17) : FullFormula',
        'WildCycles.Finish.afterSixteen : FullFormula ↔ AfterSixteen',
        'WildCycles.Finish.sixEquivalence : SixTests ↔ ∀ (s t : Nat), 3 ≤ s → s ≤ t → s ≤ 18 → Exact s t (answer s t)',
        'WildCycles.Finish.sufficient19 (proved : SixTests) (solve : FromSeven) : FullFormula',
        'WildCycles.Finish.exact1516 : Exact 15 16 20',
        'WildCycles.Finish.exact1517 : Exact 15 17 21',
        'WildCycles.Finish.throughFifteen {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (sm : s ≤ 15) : Exact s t (answer s t)',
        'WildCycles.Finish.sufficient16 (solve : RestrictedExtension) : FullFormula',
        'WildCycles.Finish.afterFifteen : FullFormula ↔ AfterFifteen'):
        need(' '.join(statement.split()) in ' '.join(text.split()),'Check the statement '+statement)
    need('WildCycles.Finish.sufficient (localProof : LocalExtension) : FullFormula' in text, 'Check the exact remaining premise of Note XV')
    need('WildCycles.from_remainder (h : Remainder) : FullFormula' in text,'Check the open premise')
    need('Remainder ↔ Tests10to12 ∧ Tests13 ∧ RestrictedFive ∧ RestrictedOdd' in text,'Check the remaining hypotheses')
    need('Tests10to12 ∧ Tests13 ∧ Tests14 14 ∧ FiveAfter14 ∧ RestrictedOdd' in text,'Check the final hypotheses')
    need('Tests10to12 ∧ Tests13 ∧ Tests14 14 ∧ FiveAfter14 ∧ StrongOdd' in text,'Check the strengthened odd-order hypothesis')
    need("FullFormula ↔ Tests10to12 ∧ SmallCase ∧ LargeCase ∧ RegularBorder ∧ ShortBorder ∧ FinalCase" in text,"Wrong conditions for the paper route")
    need("WildCycles.Track.main_reduction : FullFormula ↔ Forty ∧ FirstStrip" in text,"Wrong preliminary strip")
    need("WildCycles.Track.sharp_reduction : FullFormula ↔ ThirtySix ∧ ShortStrip" in text,"Wrong final strip")
    need("WildCycles.Track.final_reduction : FullFormula ↔ TwentySeven ∧ ShortStrip" in text,"Wrong last strip")
    need("FullFormula ↔ FiniteLeft ∧ LargeLeft ∧ RegularBorder ∧ ShortBorder ∧ FinalCase" in text,"Wrong alternate statement")
    need("(zone : s ≤ 9 ∨ boundIX s ≤ t ∨ 10 ≤ s ∧ bound s ≤ t ∨ 11 ≤ s ∧ line s ≤ t) : Exact s t (answer s t)" in text, "Check the unconditional ranges")
    need("(base : Forces (target s t) s t)" in text and "(le : t ≤ u) : Exact s u (answer s u)" in text, "Missing row hypothesis")
    need("WildCycles.Track.odd_verified : StrongOdd" in text,"Wrong strong odd-order result")
    need("WildCycles.Track.restricted_odd_verified : RestrictedOdd" in text, "Wrong restricted odd-order result")
    need("WildCycles.Track.reduced : FullFormula ↔ TwentyFive ∧ ThreeStrip" in text, "Wrong remaining conditions")
    need("WildCycles.Track.five_route (d : DiracStatement) (w : WeakStatement) :" in text,"Missing conditions for alternate route")
    need("WildCycles.Track.residual : FullFormula ↔ TwentyFive ∧ ThinPeaks" in text,"Wrong obstruction statement")
    need("WildCycles.Track.reduced18 : FullFormula ↔ Eighteen ∧ ThreeStrip" in text,"Wrong strip in final theorem")
    need("WildCycles.Track.peaks_reduction : FullFormula ↔ Eighteen ∧ PeaksLeft" in text,"Wrong peak condition")
    need("WildCycles.Track.remaining_five (d : DiracStatement) (w : WeakStatement) :" in text and "FullFormula ↔ Eighteen ∧ Tests13 ∧ RestrictedFive" in text,"Wrong alternate route")
    need("WildCycles.Track.reduced9 : FullFormula ↔ NineLeft ∧ ThreeStrip" in text,"Wrong nine-test reduction")
    need("WildCycles.Track.final_strip : FullFormula ↔ EightLeft ∧ ThreeStrip" in text,"Missing finite or unbounded part")
    need("WildCycles.Track.final_peaks : FullFormula ↔ EightLeft ∧ Unresolved" in text,"Wrong final peak condition")
    need("WildCycles.Track.final_five (d : DiracStatement) (w : WeakStatement) :" in text and "FullFormula ↔ EightLeft ∧ Tests13 ∧ RestrictedFive" in text,"Missing hypotheses in alternate reduction")
    need("WildCycles.Table.ten_test : RingTest 10 10 3" in text,"Wrong local ten-cycle statement")
    need("WildCycles.Track.ten_row {t : Nat} (ht : 10 ≤ t) : Exact 10 t (t + 3)" in text,"Missing all-length row")
    need("WildCycles.Track.all_small {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (le : s ≤ 10) : Exact s t (answer s t)" in text,"Wrong small range")
    need("WildCycles.Track.six_strip : FullFormula ↔ SixLeft ∧ ThreeStrip" in text,"Missing six-test reduction")
    need("WildCycles.Track.six_peaks : FullFormula ↔ SixLeft ∧ Unresolved" in text,"Missing peak reduction")
    need("WildCycles.Track.six_five (d : DiracStatement) (w : WeakStatement) : FullFormula ↔ SixLeft ∧ Tests13 ∧ RestrictedFive" in text,"Check the two additional premises")
    need("WildCycles.Track.five_strip : FullFormula ↔ FiveLeft ∧ ThreeStrip" in text,"Wrong final strip")
    need("WildCycles.Track.five_peaks : FullFormula ↔ FiveLeft ∧ AboveLeft" in text,"Wrong final degree condition")
    need("WildCycles.Track.five_alternative (d : DiracStatement) (w : WeakStatement) :" in text and "FullFormula ↔ FiveLeft ∧ Tests13 ∧ RestrictedFive" in text,"Missing conditions")
    need("WildCycles.Track.perfect_peak" in text and "(length : m = 3 * D) (many : Picks D (Mask G c x)) (cap : Cap G m D)" in text and "(large : 4 ≤ D) : Has n (3 * D) G.red" in text,"Missing equality lemma")
    need("WildCycles.Track.three_strip : FullFormula ↔ ThreeLeft ∧ ThreeStrip" in text,"Wrong strip in the last reduction")
    need("WildCycles.Track.three_peaks : FullFormula ↔ ThreeLeft ∧ NarrowLeft" in text,"Wrong peak condition in the last reduction")
    need("WildCycles.Track.three_alternative (d : DiracStatement) (w : WeakStatement) :" in text and "FullFormula ↔ ThreeLeft ∧ Tests13 ∧ RestrictedFive" in text,"Missing conditions")
    need("WildCycles.Track.smaller_peak" in text and "(width : n = m + D) (length : m = 3 * D - 1) (large : 4 ≤ D)" in text and "Has n (3 * D - 1) G.red" in text,"Wrong almost equal case")
    need("WildCycles.Track.trim_peak" in text and "(space : 2 * D + d + 1 ≤ m) (len : 2 ≤ k) (small : k ≤ D + 1) (thin : m ≤ 3 * D)" in text,"Wrong trimming lemma")
    need("WildCycles.Track.strip_only : FullFormula ↔ ThreeStrip" in text,"Wrong unbounded reduction")
    need("WildCycles.Track.tests_verified : Tests10to12" in text,"Missing finite theorem")
    need("WildCycles.Track.all_twelve {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (sm : s ≤ 12) : Exact s t (answer s t)" in text, "Check the first twelve rows")
    need("WildCycles.Track.range_all {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (ok : s ≤ 12 ∨ line s ≤ t) : Exact s t (answer s t)" in text, "Check the combined result")
    need("WildCycles.Track.peaks_only : FullFormula ↔ NarrowLeft" in text, "Check the degree form")
    need("WildCycles.Track.pair_thirteen : Tests13 ↔ PairThirteen" in text, "Missing thirteenth-row equivalence")
    need("WildCycles.Track.last_five (d : DiracStatement) (w : WeakStatement) : FullFormula ↔ PairThirteen ∧ RestrictedFive" in text, "Missing hypotheses in alternate formulation")
    for test,pair in [(10,'11 11 4'),(12,'12 13 5'),(13,'12 14 5')]:
        need(f"WildCycles.Table.test{test} : RingTest {pair}" in text, f"Missing proof at {pair}")
    need('WildCycles.Track.five_only : FullFormula ↔ FiveStarts' in text,'Check the unconditional five-family reduction')
    need('WildCycles.Track.tests13_done : Tests13' in text,'Missing finite row')
    need('WildCycles.Track.all_thirteen {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (sm : s ≤ 13) : Exact s t (answer s t)' in text,'Wrong scope')
    need('WildCycles.Track.diagonal_done : Exact 13 13 17' in text,'Missing diagonal')
    need('WildCycles.Track.total_range {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (ok : s ≤ 13 ∨ line s ≤ t) : Exact s t (answer s t)' in text,'Check the final range')
    need('WildCycles.Track.final_target : FullFormula ↔ FiveRemaining' in text,'Missing the final open hypothesis')
    for statement in (
        'WildCycles.Table.cert14 : RingTest 14 14 5',
        'WildCycles.Track.diag14 : Exact 14 14 18',
        'WildCycles.Track.diag15 : Exact 15 15 20',
        'WildCycles.Track.remaining_iff : FullFormula ↔ OpenStarts',
        'WildCycles.Track.one_more {s t : Nat} (hs : 4 ≤ s) (ht : s ≤ t) : Forces (t + thirds s) s t',
        'WildCycles.Track.diagonal_multiples {h : Nat} (hh : 2 ≤ h) : Exact (3 * h) (3 * h) (4 * h)',
        'WildCycles.Track.everywhere {s t : Nat} (hs : 3 ≤ s) (ht : s ≤ t) (range : s ≤ 14 ∨ ¬Five s t) : Exact s t (answer s t)',
        'WildCycles.Track.universal_conclusion :',
        '(∀ (s t : Nat), 3 ≤ s → s ≤ t → Exact s t (answer s t) ∨ 15 ≤ s ∧ Five s t ∧ Exact s t (answer s t + 1)) ∧',
        '(∀ (h : Nat), 2 ≤ h → Exact (3 * h) (3 * h) (4 * h)) ∧ (FullFormula ↔ OpenStarts)'):
        need(statement in text,'Check the theorem statement '+statement)
    for statement in (
        'WildCycles.Track.large_fifteen : RingTest 15 16 7',
        'WildCycles.Track.first_open : Exact 15 16 20 ↔ RingTest 15 16 6',
        'WildCycles.Track.last_window : FullFormula ↔ FinalWindow',
        'WildCycles.Track.counting_limit {h : Nat} (hh : 6 ≤ h) :',
        'WildCycles.Track.final_height {x s t D : Nat} (hs : 15 ≤ s) (ht : s ≤ t) (f : Five s t) (J : Game (target s t))',
        '((5 * D + if 4 ≤ t - 1 - 2 * D then 1 else 0) + if 5 ≤ t - 1 - 2 * D then 1 else 0) ≤ t - 1 + 2 * (s - thirds s) ∧',
        '(s = 15 → t = 16 → D ≤ 6)'):
        need(statement in text,'Check the theorem statement '+statement)
    for statement in (
        'WildCycles.Track.five_outlet {x s t D : Nat} (hs : 15 ≤ s) (ht : s ≤ t) (f : Five s t) (J : Game (target s t))',
        '(lo : s - 2 * thirds s < D) : Outlet J C x',
        'WildCycles.Track.fifteen_out {x : Nat} (J : Game 20) (nr : ¬Has 20 15 J.red) (nb : ¬Has 20 16 J.blue)',
        '(C : Tour 20 15 J.blue) (hx : C.Out x) (h : Picks 6 (Mask J C x)) : Outlet J C x ∧ Picks 7 (UnionMask J C)',
        'WildCycles.Track.spread_window : FullFormula ↔ SpreadWindow',
        'WildCycles.Track.six_spread : Exact 15 16 20 ↔ SixSpread',
        'WildCycles.Track.sharp_example {h : Nat} (H : 3 ≤ h) :',
        '(∀ (y : Nat), C.Out y → Covered (2 * h + 1) (Mask J C y)) ∧ Count (2 * h + 2) (UnionMask J C)'):
        need(statement in text,'Check the theorem statement '+statement)
    need('WildCycles.Track.results :' in text and '(FullFormula ↔ SpreadWindow) ∧ (Exact 15 16 20 ↔ SixSpread)' in text, 'Check final conclusion')
    print(f'{path.name} has {len(result)} dependency records. {len(clean)} axiom-free. Remaining reports use only standard axioms.')
    return result
if len(sys.argv)>1 and sys.argv[1]=='--stdin':
    lines=[]
    for line in sys.stdin:
        print(line,end='',flush=True)
        lines.append(line)
    check(Path('compiler-output'),True,''.join(lines))
else:
    a=check(records/'Lean-XVII.txt',True)
    if len(sys.argv)>1:
        b=check(Path(sys.argv[1]),True)
        need(a==b,'The new build dependency records differ')
