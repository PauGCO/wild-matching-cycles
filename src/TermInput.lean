import Lean
import TagsTwelveXI

/- The decoder constructs ordinary Lean terms. Each declaration is submitted
   as a theorem to the kernel with addDecl. There is no evaluation oracle. -/
set_option autoImplicit false
set_option maxRecDepth 8192
open Lean
namespace CycleDecode
def read16 (s : ByteArray) (i : Nat) : Nat :=
  (s.get! (2*i)).toNat + 256*(s.get! (2*i+1)).toNat
def num (i : Nat) := mkRawNatLit i
def config : Array Expr := #[num 18,num 13,num 14,num 5]
def desk : Expr := mkAppN (mkConst ``WildCycles.Table.Desk) config
def feature (field : Name) (depth : Nat) : Expr :=
  mkApp (mkAppN (mkConst field) config) (mkBVar depth)
def color (b : Bool) (depth : Nat) : Expr :=
  feature (if b then ``WildCycles.Table.Desk.b else ``WildCycles.Table.Desk.r) depth
def link (e depth : Nat) : Expr :=
  mkApp2 (color (324≤e) depth) (num ((e%324)/18)) (num (e%18))
def frame (d : ByteArray) (i depth count : Nat) (body : Expr) (typeOnly : Bool) : Expr := Id.run do
  let mut term := body
  for k in [:count] do
    let j := count-1-k
    let x := link (read16 d (i+j)) (depth+j)
    term := if typeOnly then mkForall `h .default x term else mkLambda `h .default x term
  return term

def cycle (d : ByteArray) (i depth : Nat) (blue : Bool) : Expr := Id.run do
  let mut tag := 0
  for k in [:14] do
    tag := tag + ((k+1) <<< (4*read16 d (i+k)))
  let mut pf := mkApp3 (mkConst ``WildCycles.Table.fast14) (color blue depth) (num 18) (num tag)
  for k in [:14] do
    pf := mkApp pf (num (read16 d (i+k)))
  for k in [:14] do
    pf := mkApp pf (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (num (k+1)))
  for k in [:14] do
    let a := read16 d (i+k)
    let b := read16 d (i+(k+1)%14)
    let h := mkBVar (read16 d (i+14+k))
    let symm := feature (if blue then ``WildCycles.Table.Desk.bs else ``WildCycles.Table.Desk.rs) depth
    pf := mkApp pf (if a<b then h else mkApp3 symm (num b) (num a) h)
  let no := feature (if blue then ``WildCycles.Table.Desk.nb else ``WildCycles.Table.Desk.nr) depth
  return mkApp no pf

partial def proof (d : ByteArray) (names : Array Name) (pos depth : Nat) : Expr × Nat := Id.run do
  let op := read16 d pos
  if op == 1 || op == 2 then return (cycle d (pos+1) depth (op==2),pos+29)
  let mut term := mkApp (mkConst names[read16 d (pos+1)]!) (mkBVar depth)
  let count := read16 d (pos+2)
  let mut i := pos+3
  for _ in [:count] do
    if op == 0 then
      term := mkApp term (mkBVar (read16 d i))
      i := i+1
    else
      let extra := read16 d i
      let (child,next) := proof d names (i+1+extra) (depth+extra)
      term := mkApp term (frame d (i+1) depth extra child false)
      i := next
  return (term,i)

def submit (d : ByteArray) (names : Array Name) : CoreM Unit := do
  let mut i := 0
  while i*2<d.size do
    let name := names[read16 d i]!
    let depth := read16 d (i+1)
    let (body,next) := proof d names (i+2+depth) depth
    let type := mkForall `P .default desk (frame d (i+2) 0 depth (mkConst ``False) true)
    let value := mkLambda `P .default desk (frame d (i+2) 0 depth body false)
    addDecl (.thmDecl {name,levelParams:=[],type,value})
    i := next
  unless i*2=d.size do throwError "Incomplete certificate"

elab "proveGroup " id:str : command => do
  let path := "Derived/" ++ id.getString
  let lines ← IO.FS.lines (path ++ ".names")
  let names := lines.map fun s => Name.str `WildCycles.Table.Fourteen s
  let bytes ← IO.FS.readBinFile (path ++ ".terms")
  Elab.Command.liftCoreM (submit bytes names)
end CycleDecode
