import ExposeXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e t r w : Nat} {G : Game n}
  {p q s h : List Nat} {P V J : Nat → Prop} {R : Adj}

/-- R may include private tokens for exceptional vertices. A shared
token must be a genuine red connector. -/
def Shared (G : Game n) (P V : Nat → Prop) (R : Adj) :=
   ∀{x y z},P x → P y → x≠y → R x z → R y z → V z ∧ G.red x z ∧ G.red y z

def Block (G : Game n) (P V J : Nat → Prop) (R : Adj)
    (p : List Nat) (b a : Nat) :=
  ∀{x y z d B}, x≠y → R x z → R y z → b=B+1 → Crew G P V J (z::p) B a d → False

def Seen (G : Game n) (P V J : Nat → Prop) (R : Adj)
    (p : List Nat) (b a c z : Nat) :=
  ∃ x j,Lead G P V J p b a c x j ∧ R x z

theorem Block.swap (t : Block G P V J R p b a) (pe : p.Perm q) : Block G P V J R q b a :=
  fun ne l r eq h => t ne l r eq (h.perm (.cons _ pe.symm))

theorem Block.rest (h : Block G P V J R (q++p) (b+1) (a+i+j))
    (t : Rod G P V J q x y i j) : Block G P V J R p b a := by
  intro u v z d B ne l r eq crew
  apply h ne l r (show b+1=B+1+1 by omega)
  apply (Crew.push t crew).perm
  exact List.perm_middle

theorem add_head (q0 : Rod G P V J q x y 0 j) (p0 : Crew G P V J p b a c) :
    Lead G P V J (q++p) (b+1) (a+j) c x j :=
  ⟨_,_,_,_,_,.refl _,q0,p0,rfl,rfl⟩

theorem add_quota (q0 : Rod G P V J q x y 0 j) (p0 : Crew G P V J p b a c)
    (nd : (q++p).Nodup) (share : Shared G P V R)
    (blocked : Block G P V J R (q++p) (b+1) (a+j))
    (lead : Picks v (R x)) (tail : Picks k (Seen G P V J R p b a c)) :
    Picks (v+k) (Seen G P V J R (q++p) (b+1) (a+j) c) := by
  refine picks_join lead tail ?_ (fun _ z => ⟨_,_,add_head q0 p0,z⟩) ?_
  · rintro z h ⟨u,i,t,e⟩
    have ne := (List.nodup_append.mp nd).2.2 _ q0.walk.memL _ t.info.2.2.1
    obtain ⟨vz,hx,hu⟩ := share q0.left.base t.info.2.1 ne h e
    obtain ⟨_,joined⟩ := t.splice q0 vz hu hx
    exact blocked ne h e rfl joined
  rintro z ⟨u,i,t,e⟩
  exact ⟨u,i,by simpa using t.more q0,e⟩

/-- Count actual path systems. Every path with at least one free end gives v
choices. Every path with two free ends contributes a further t. -/
theorem quota (crew : Crew G P V J p b a c) (nd : p.Nodup)
    (share : Shared G P V R) (blocked : Block G P V J R p b a)
    (each : ∀{x j}, Lead G P V J p b a c x j → Picks (v+(1-j)*t) (R x)) :
    Picks ((b-c)*v+(b+c-a)*t) (Seen G P V J R p b a c) := by
  induction crew with
  | nil => simp;exact ⟨id,by intro i h;omega,by intro i j h;omega⟩
  | @push q p x y i j b a c rod rem ih =>
    have := rem.limits
    have tail := ih (List.nodup_append.mp nd).2.1 (blocked.rest rod)
      (fun {_ _} f => each (f.more rod))
    have go : ∀ {r l w z}, Rod G P V J r w z 0 l → r.Perm q →
        i+j=l → min i j=0 → l≤1 →
        Picks ((b+1-(c+min i j))*v+(b+1+(c+min i j)-(a+i+j))*t)
          (Seen G P V J R (q++p) (b+1) (a+i+j) (c+min i j)) := by
      intro r l w z h e hl m le
      have size : a+i+j=a+l := by omega
      have hc : c+min i j=c := by omega
      rw [size] at blocked;rw [size,hc] at each ⊢
      have pe := e.append_right p
      have first := each ((add_head h rem).move pe)
      have good := add_quota h rem (pe.symm.nodup nd) share (blocked.swap pe.symm) first tail
      have same : (b+1-c)*v+(b+1+c-(a+l))*t=v+(1-l)*t+((b-c)*v+(b+c-a)*t) := by
        rw [show b+1-c=(b-c)+1 by omega,show b+1+c-(a+l)=b+c-a+(1-l) by omega,
          Nat.succ_mul,Nat.add_mul];omega
      rw [same]
      apply picks_mono good (Nat.le_refl _)
      rintro u ⟨_,_,f,g⟩
      exact ⟨_,_,f.move pe,g⟩
    have := rod.left.lim;have := rod.right.lim
    by_cases zero : i=0
    · subst i;exact go rod (.refl _) (by omega) (by omega) (by omega)
    by_cases back : j=0
    · subst j;exact go rod.back (List.reverse_perm q) (by omega) (by omega) (by omega)
    rw [show b+1-(c+min i j)=b-c by omega,show b+1+(c+min i j)-(a+i+j)=b+c-a by omega]
    apply picks_mono tail (Nat.le_refl _)
    rintro u ⟨_,_,f,g⟩
    exact ⟨_,_,f.more rod,g⟩
  | perm _ e ih =>
    have tail := ih (e.symm.nodup nd) (blocked.swap e.symm) (fun {_ _} f => each (f.move e))
    apply picks_mono tail (Nat.le_refl _)
    rintro u ⟨_,_,f,g⟩
    exact ⟨_,_,f.move e,g⟩

theorem quota_lead (lead : Lead G P V J p b a c x j) (nd : p.Nodup)
    (share : Shared G P V R) (blocked : Block G P V J R p b a)
    (each : ∀{x j}, Lead G P V J p b a c x j → Picks v (R x))
    (more : Picks (v+t) (R x)) :
    Picks ((b-c)*v+t) (Seen G P V J R p b a c) := by
  obtain ⟨q,r,y,B,D,pe,h,s,rfl,rfl⟩ := lead
  have full := pe.nodup nd
  have block : Block G P V J R (q++r) (B+1) (D+j) := blocked.swap pe
  have low := quota (v:=v) (t:=0) s (List.nodup_append.mp full).2.1 share (block.rest h)
    (by intro a b f;simpa using each ((f.more h).move pe.symm))
  have := s.limits
  have good := add_quota h s full share block more low
  rw [show B+1-c=B-c+1 by omega,Nat.succ_mul]
  apply picks_mono good (by simp;omega)
  rintro z ⟨_,_,t,g⟩
  exact ⟨_,_,t.move pe.symm,g⟩

#print axioms Finish.add_quota
#print axioms Finish.quota
#print axioms Finish.quota_lead
end WildCycles.Finish
