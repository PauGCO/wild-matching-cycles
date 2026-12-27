import Access
/- A partial path cover. The occupied gaps can be kept under segment reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split
variable {n m k l i j p a b z w D h : Nat} {G : Game n} {P Q X U V : Nat → Prop}
    {f u v : Nat → Nat}

theorem distinct_supply (stock : Picks h P) (T : Nat → Nat → Prop)
    (room : ∀u,P u → Picks k (T u)) (dis : ∀u v,P u → P v → u≠v → Sep (T u) (T v))
    (inside : ∀u,P u → ∀v,T u v → Q v) :
    Picks (h*k) Q := by
  induction h generalizing P Q with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
  | succ h ih =>
    obtain ⟨x,hx⟩ := first_at stock (by omega)
    have rest := drop_set (p:=h) stock (one_cover x) (by omega)
    let W := fun v => Q v ∧ ¬T x v
    have r : Picks (h*k) W := by
      apply ih rest (fun u t => room u t.1) (fun u v t e => dis u v t.1 e.1)
      exact fun u t v e => ⟨inside _ t.1 _ e,dis u x t.1 hx t.2 v e⟩
    rw [Nat.succ_mul]
    exact picks_join r (room _ hx) (fun _ q => q.2) (fun _ q => q.1) (inside _ hx)

structure Pack (G : Game n) (P V : Nat → Prop) (p j : Nat) (f u v : Nat → Nat) : Prop where
  row : Row P p f
  gaps : Row (fun t => t+1<p) j u
  ways : Row V j v
  edge : ∀i,i<j → G.red (f (u i)) (v i) ∧ G.red (f (u i+1)) (v i)

def shiftGap (a b t : Nat) := if a<t ∧ t<b then a+b-t else t

end WildCycles.Split
