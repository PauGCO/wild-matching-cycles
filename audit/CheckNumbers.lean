import Init
set_option autoImplicit false
namespace NumericalCheck
def classicalValue (s t : Nat) : Nat :=
  if s = t ∧ (s = 3 ∨ s = 4) then 6
  else if s%2 = 1 then 2*t-1
  else if t%2 = 0 then t+s/2-1
  else max (t+s/2-1) (2*s-1)

def threshold (s t : Nat) : Nat :=
  if s=3 ∧ t=3 then 5 else if s=t ∧ s%3=0 then 4*(s/3) else t+(s-1)/3

-- Arithmetic comparison only. The classical formula itself is external.
theorem coincidence (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :
    threshold s t = classicalValue s t ↔ (s=4 ∧ 6≤t) ∨ (s=6 ∧ t=6) := by
  unfold threshold classicalValue
  repeat (first | split | omega)
  all_goals omega
#print axioms coincidence
-- Published small classical values, R(C_s,C_t) column, table Va,
-- S. P. Radziszowski, Small Ramsey Numbers, DS1.18, p. 26.
example : classicalValue 3 3 = 6 := by decide
example : classicalValue 3 4 = 7 := by decide
example : classicalValue 3 5 = 9 := by decide
example : classicalValue 3 6 = 11 := by decide
example : classicalValue 3 7 = 13 := by decide
example : classicalValue 3 8 = 15 := by decide
example : classicalValue 3 9 = 17 := by decide
example : classicalValue 3 10 = 19 := by decide
example : classicalValue 4 4 = 6 := by decide
example : classicalValue 4 5 = 7 := by decide
example : classicalValue 4 6 = 7 := by decide
example : classicalValue 4 7 = 8 := by decide
example : classicalValue 4 8 = 9 := by decide
example : classicalValue 4 9 = 10 := by decide
example : classicalValue 4 10 = 11 := by decide
example : classicalValue 5 5 = 9 := by decide
example : classicalValue 5 6 = 11 := by decide
example : classicalValue 5 7 = 13 := by decide
example : classicalValue 5 8 = 15 := by decide
example : classicalValue 5 9 = 17 := by decide
example : classicalValue 5 10 = 19 := by decide
example : classicalValue 6 6 = 8 := by decide
example : classicalValue 6 7 = 11 := by decide
example : classicalValue 6 8 = 10 := by decide
example : classicalValue 6 9 = 11 := by decide
example : classicalValue 6 10 = 12 := by decide
example : classicalValue 7 7 = 13 := by decide
example : classicalValue 7 8 = 15 := by decide
example : classicalValue 7 9 = 17 := by decide
example : classicalValue 7 10 = 19 := by decide
example : classicalValue 8 8 = 11 := by decide
example : classicalValue 8 9 = 15 := by decide
example : classicalValue 8 10 = 13 := by decide
example : classicalValue 9 9 = 17 := by decide
example : classicalValue 9 10 = 19 := by decide
example : classicalValue 10 10 = 14 := by decide
end NumericalCheck
