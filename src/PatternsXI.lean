import ListRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem c13_three {a0 a1 a2 x0 x1 v0 v1 v2 : Nat}
    (R : Regions G A V X 5)
    (pc : Picks 4 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ha0 : A a0) (ha1 : A a1) (ha2 : A a2)
    (da0a1 : a0≠a1) (da0a2 : a0≠a2) (da1a2 : a1≠a2)
    (hx0 : X x0) (hx1 : P x1)
    (nx0 : ¬P x0)

    (hv0 : V v0) (hv1 : V v1) (hv2 : V v2)
    (dv0v1 : v0≠v1) (dv0v2 : v0≠v2) (dv1v2 : v1≠v2)
    (ea0v0 : G.red a0 v0)
    (ev0x0 : G.red v0 x0)
    (ex0v1 : G.red x0 v1)
    (ev1a1 : G.red v1 a1)
    (ex1v2 : G.red x1 v2)
    (ev2a2 : G.red v2 a2) : Has n 13 G.red := by
  obtain ⟨a3,ha3,free3a⟩ := has_extra R.size (((one_cover a0).add (one_cover a1)).add (one_cover a2)) (by decide)
  have da0a3 : a0≠a3 := fun e => free3a (.inl (.inl e.symm))
  have da1a3 : a1≠a3 := fun e => free3a (.inl (.inr e.symm))
  have da2a3 : a2≠a3 := fun e => free3a (.inr e.symm)
  obtain ⟨a4,ha4,free4a⟩ := has_extra R.size ((((one_cover a0).add (one_cover a1)).add (one_cover a2)).add (one_cover a3)) (by decide)
  have da0a4 : a0≠a4 := fun e => free4a (.inl (.inl (.inl e.symm)))
  have da1a4 : a1≠a4 := fun e => free4a (.inl (.inl (.inr e.symm)))
  have da2a4 : a2≠a4 := fun e => free4a (.inl (.inr e.symm))
  have da3a4 : a3≠a4 := fun e => free4a (.inr e.symm)
  obtain ⟨x2,hx2,free2x⟩ := has_extra pc (one_cover x1) (by decide)
  have dx1x2 : x1≠x2 := fun e => free2x e.symm
  obtain ⟨x3,hx3,free3x⟩ := has_extra pc ((one_cover x1).add (one_cover x2)) (by decide)
  have dx1x3 : x1≠x3 := fun e => free3x (.inl e.symm)
  have dx2x3 : x2≠x3 := fun e => free3x (.inr e.symm)
  obtain ⟨x4,hx4,free4x⟩ := has_extra pc (((one_cover x1).add (one_cover x2)).add (one_cover x3)) (by decide)
  have dx1x4 : x1≠x4 := fun e => free4x (.inl (.inl e.symm))
  have dx2x4 : x2≠x4 := fun e => free4x (.inl (.inr e.symm))
  have dx3x4 : x3≠x4 := fun e => free4x (.inr e.symm)
  apply list_circle (L:=[a0,v0,x0,v1,a1,x2,a3,x3,a4,x1,v2,a2,x4]) _ rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (R.ba _ ha0)
    · exact (R.bv _ hv0)
    · exact (R.bx _ hx0)
    · exact (R.bv _ hv1)
    · exact (R.ba _ ha1)
    · exact (R.bx _ (px _ hx2))
    · exact (R.ba _ ha3)
    · exact (R.bx _ (px _ hx3))
    · exact (R.ba _ ha4)
    · exact (R.bx _ (px _ hx1))
    · exact (R.bv _ hv2)
    · exact (R.ba _ ha2)
    · exact (R.bx _ (px _ hx4))
  · intro i hi
    rcases indices13 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea0v0
    · exact ev0x0
    · exact ex0v1
    · exact ev1a1
    · exact G.rsymm _ _ (rich _ hx2 _ ha1)
    · exact rich _ hx2 _ ha3
    · exact G.rsymm _ _ (rich _ hx3 _ ha3)
    · exact rich _ hx3 _ ha4
    · exact G.rsymm _ _ (rich _ hx1 _ ha4)
    · exact ex1v2
    · exact ev2a2
    · exact G.rsymm _ _ (rich _ hx4 _ ha2)
    · exact rich _ hx4 _ ha0
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨(R.av.ne ha0 hv0),(R.ax.ne ha0 hx0),(R.av.ne ha0 hv1),da0a1,(R.ax.ne ha0 (px _ hx2)),da0a3,(R.ax.ne ha0 (px _ hx3)),da0a4,(R.ax.ne ha0 (px _ hx1)),(R.av.ne ha0 hv2),da0a2,(R.ax.ne ha0 (px _ hx4))⟩,⟨(R.vx.ne hv0 hx0),dv0v1,(Ne.symm (R.av.ne ha1 hv0)),(R.vx.ne hv0 (px _ hx2)),(Ne.symm (R.av.ne ha3 hv0)),(R.vx.ne hv0 (px _ hx3)),(Ne.symm (R.av.ne ha4 hv0)),(R.vx.ne hv0 (px _ hx1)),dv0v2,(Ne.symm (R.av.ne ha2 hv0)),(R.vx.ne hv0 (px _ hx4))⟩,⟨(Ne.symm (R.vx.ne hv1 hx0)),(Ne.symm (R.ax.ne ha1 hx0)),(fun e => nx0 (e.symm ▸ hx2)),(Ne.symm (R.ax.ne ha3 hx0)),(fun e => nx0 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha4 hx0)),(fun e => nx0 (e.symm ▸ hx1)),(Ne.symm (R.vx.ne hv2 hx0)),(Ne.symm (R.ax.ne ha2 hx0)),(fun e => nx0 (e.symm ▸ hx4))⟩,⟨(Ne.symm (R.av.ne ha1 hv1)),(R.vx.ne hv1 (px _ hx2)),(Ne.symm (R.av.ne ha3 hv1)),(R.vx.ne hv1 (px _ hx3)),(Ne.symm (R.av.ne ha4 hv1)),(R.vx.ne hv1 (px _ hx1)),dv1v2,(Ne.symm (R.av.ne ha2 hv1)),(R.vx.ne hv1 (px _ hx4))⟩,⟨(R.ax.ne ha1 (px _ hx2)),da1a3,(R.ax.ne ha1 (px _ hx3)),da1a4,(R.ax.ne ha1 (px _ hx1)),(R.av.ne ha1 hv2),da1a2,(R.ax.ne ha1 (px _ hx4))⟩,⟨(Ne.symm (R.ax.ne ha3 (px _ hx2))),dx2x3,(Ne.symm (R.ax.ne ha4 (px _ hx2))),(Ne.symm dx1x2),(Ne.symm (R.vx.ne hv2 (px _ hx2))),(Ne.symm (R.ax.ne ha2 (px _ hx2))),dx2x4⟩,⟨(R.ax.ne ha3 (px _ hx3)),da3a4,(R.ax.ne ha3 (px _ hx1)),(R.av.ne ha3 hv2),(Ne.symm da2a3),(R.ax.ne ha3 (px _ hx4))⟩,⟨(Ne.symm (R.ax.ne ha4 (px _ hx3))),(Ne.symm dx1x3),(Ne.symm (R.vx.ne hv2 (px _ hx3))),(Ne.symm (R.ax.ne ha2 (px _ hx3))),dx3x4⟩,⟨(R.ax.ne ha4 (px _ hx1)),(R.av.ne ha4 hv2),(Ne.symm da2a4),(R.ax.ne ha4 (px _ hx4))⟩,⟨(Ne.symm (R.vx.ne hv2 (px _ hx1))),(Ne.symm (R.ax.ne ha2 (px _ hx1))),dx1x4⟩,⟨(Ne.symm (R.av.ne ha2 hv2)),(R.vx.ne hv2 (px _ hx4))⟩,(R.ax.ne ha2 (px _ hx4))⟩

theorem c13_both {a0 a1 x0 x1 x2 v0 v1 v2 : Nat}
    (R : Regions G A V X 5)
    (pc : Picks 4 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ha0 : A a0) (ha1 : A a1)
    (da0a1 : a0≠a1)
    (hx0 : X x0) (hx1 : P x1) (hx2 : P x2)
    (nx0 : ¬P x0)
    (dx1x2 : x1≠x2)
    (hv0 : V v0) (hv1 : V v1) (hv2 : V v2)
    (dv0v1 : v0≠v1) (dv0v2 : v0≠v2) (dv1v2 : v1≠v2)
    (ea0v0 : G.red a0 v0)
    (ev0x0 : G.red v0 x0)
    (ex0v1 : G.red x0 v1)
    (ev1a1 : G.red v1 a1)
    (ex1v2 : G.red x1 v2)
    (ev2x2 : G.red v2 x2) : Has n 13 G.red := by
  obtain ⟨a2,ha2,free2a⟩ := has_extra R.size ((one_cover a0).add (one_cover a1)) (by decide)
  have da0a2 : a0≠a2 := fun e => free2a (.inl e.symm)
  have da1a2 : a1≠a2 := fun e => free2a (.inr e.symm)
  obtain ⟨a3,ha3,free3a⟩ := has_extra R.size (((one_cover a0).add (one_cover a1)).add (one_cover a2)) (by decide)
  have da0a3 : a0≠a3 := fun e => free3a (.inl (.inl e.symm))
  have da1a3 : a1≠a3 := fun e => free3a (.inl (.inr e.symm))
  have da2a3 : a2≠a3 := fun e => free3a (.inr e.symm)
  obtain ⟨a4,ha4,free4a⟩ := has_extra R.size ((((one_cover a0).add (one_cover a1)).add (one_cover a2)).add (one_cover a3)) (by decide)
  have da0a4 : a0≠a4 := fun e => free4a (.inl (.inl (.inl e.symm)))
  have da1a4 : a1≠a4 := fun e => free4a (.inl (.inl (.inr e.symm)))
  have da2a4 : a2≠a4 := fun e => free4a (.inl (.inr e.symm))
  have da3a4 : a3≠a4 := fun e => free4a (.inr e.symm)
  obtain ⟨x3,hx3,free3x⟩ := has_extra pc ((one_cover x1).add (one_cover x2)) (by decide)
  have dx1x3 : x1≠x3 := fun e => free3x (.inl e.symm)
  have dx2x3 : x2≠x3 := fun e => free3x (.inr e.symm)
  obtain ⟨x4,hx4,free4x⟩ := has_extra pc (((one_cover x1).add (one_cover x2)).add (one_cover x3)) (by decide)
  have dx1x4 : x1≠x4 := fun e => free4x (.inl (.inl e.symm))
  have dx2x4 : x2≠x4 := fun e => free4x (.inl (.inr e.symm))
  have dx3x4 : x3≠x4 := fun e => free4x (.inr e.symm)
  apply list_circle (L:=[a0,v0,x0,v1,a1,x3,a2,x4,a3,x1,v2,x2,a4]) _ rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (R.ba _ ha0)
    · exact (R.bv _ hv0)
    · exact (R.bx _ hx0)
    · exact (R.bv _ hv1)
    · exact (R.ba _ ha1)
    · exact (R.bx _ (px _ hx3))
    · exact (R.ba _ ha2)
    · exact (R.bx _ (px _ hx4))
    · exact (R.ba _ ha3)
    · exact (R.bx _ (px _ hx1))
    · exact (R.bv _ hv2)
    · exact (R.bx _ (px _ hx2))
    · exact (R.ba _ ha4)
  · intro i hi
    rcases indices13 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea0v0
    · exact ev0x0
    · exact ex0v1
    · exact ev1a1
    · exact G.rsymm _ _ (rich _ hx3 _ ha1)
    · exact rich _ hx3 _ ha2
    · exact G.rsymm _ _ (rich _ hx4 _ ha2)
    · exact rich _ hx4 _ ha3
    · exact G.rsymm _ _ (rich _ hx1 _ ha3)
    · exact ex1v2
    · exact ev2x2
    · exact rich _ hx2 _ ha4
    · exact R.red _ _ ha4 ha0 (Ne.symm da0a4)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨(R.av.ne ha0 hv0),(R.ax.ne ha0 hx0),(R.av.ne ha0 hv1),da0a1,(R.ax.ne ha0 (px _ hx3)),da0a2,(R.ax.ne ha0 (px _ hx4)),da0a3,(R.ax.ne ha0 (px _ hx1)),(R.av.ne ha0 hv2),(R.ax.ne ha0 (px _ hx2)),da0a4⟩,⟨(R.vx.ne hv0 hx0),dv0v1,(Ne.symm (R.av.ne ha1 hv0)),(R.vx.ne hv0 (px _ hx3)),(Ne.symm (R.av.ne ha2 hv0)),(R.vx.ne hv0 (px _ hx4)),(Ne.symm (R.av.ne ha3 hv0)),(R.vx.ne hv0 (px _ hx1)),dv0v2,(R.vx.ne hv0 (px _ hx2)),(Ne.symm (R.av.ne ha4 hv0))⟩,⟨(Ne.symm (R.vx.ne hv1 hx0)),(Ne.symm (R.ax.ne ha1 hx0)),(fun e => nx0 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha2 hx0)),(fun e => nx0 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha3 hx0)),(fun e => nx0 (e.symm ▸ hx1)),(Ne.symm (R.vx.ne hv2 hx0)),(fun e => nx0 (e.symm ▸ hx2)),(Ne.symm (R.ax.ne ha4 hx0))⟩,⟨(Ne.symm (R.av.ne ha1 hv1)),(R.vx.ne hv1 (px _ hx3)),(Ne.symm (R.av.ne ha2 hv1)),(R.vx.ne hv1 (px _ hx4)),(Ne.symm (R.av.ne ha3 hv1)),(R.vx.ne hv1 (px _ hx1)),dv1v2,(R.vx.ne hv1 (px _ hx2)),(Ne.symm (R.av.ne ha4 hv1))⟩,⟨(R.ax.ne ha1 (px _ hx3)),da1a2,(R.ax.ne ha1 (px _ hx4)),da1a3,(R.ax.ne ha1 (px _ hx1)),(R.av.ne ha1 hv2),(R.ax.ne ha1 (px _ hx2)),da1a4⟩,⟨(Ne.symm (R.ax.ne ha2 (px _ hx3))),dx3x4,(Ne.symm (R.ax.ne ha3 (px _ hx3))),(Ne.symm dx1x3),(Ne.symm (R.vx.ne hv2 (px _ hx3))),(Ne.symm dx2x3),(Ne.symm (R.ax.ne ha4 (px _ hx3)))⟩,⟨(R.ax.ne ha2 (px _ hx4)),da2a3,(R.ax.ne ha2 (px _ hx1)),(R.av.ne ha2 hv2),(R.ax.ne ha2 (px _ hx2)),da2a4⟩,⟨(Ne.symm (R.ax.ne ha3 (px _ hx4))),(Ne.symm dx1x4),(Ne.symm (R.vx.ne hv2 (px _ hx4))),(Ne.symm dx2x4),(Ne.symm (R.ax.ne ha4 (px _ hx4)))⟩,⟨(R.ax.ne ha3 (px _ hx1)),(R.av.ne ha3 hv2),(R.ax.ne ha3 (px _ hx2)),da3a4⟩,⟨(Ne.symm (R.vx.ne hv2 (px _ hx1))),dx1x2,(Ne.symm (R.ax.ne ha4 (px _ hx1)))⟩,⟨(R.vx.ne hv2 (px _ hx2)),(Ne.symm (R.av.ne ha4 hv2))⟩,(Ne.symm (R.ax.ne ha4 (px _ hx2)))⟩

theorem c13_bridge {a0 a1 x0 x1 x2 v0 v1 v2 : Nat}
    (R : Regions G A V X 5)
    (pc : Picks 4 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ha0 : A a0) (ha1 : A a1)
    (da0a1 : a0≠a1)
    (hx0 : X x0) (hx1 : P x1) (hx2 : P x2)
    (nx0 : ¬P x0)
    (dx1x2 : x1≠x2)
    (hv0 : V v0) (hv1 : V v1) (hv2 : V v2)
    (dv0v1 : v0≠v1) (dv0v2 : v0≠v2) (dv1v2 : v1≠v2)
    (ea0v0 : G.red a0 v0)
    (ev0x0 : G.red v0 x0)
    (ex0v2 : G.red x0 v2)
    (ev2x1 : G.red v2 x1)
    (ex2v1 : G.red x2 v1)
    (ev1a1 : G.red v1 a1) : Has n 13 G.red := by
  obtain ⟨a2,ha2,free2a⟩ := has_extra R.size ((one_cover a0).add (one_cover a1)) (by decide)
  have da0a2 : a0≠a2 := fun e => free2a (.inl e.symm)
  have da1a2 : a1≠a2 := fun e => free2a (.inr e.symm)
  obtain ⟨a3,ha3,free3a⟩ := has_extra R.size (((one_cover a0).add (one_cover a1)).add (one_cover a2)) (by decide)
  have da0a3 : a0≠a3 := fun e => free3a (.inl (.inl e.symm))
  have da1a3 : a1≠a3 := fun e => free3a (.inl (.inr e.symm))
  have da2a3 : a2≠a3 := fun e => free3a (.inr e.symm)
  obtain ⟨a4,ha4,free4a⟩ := has_extra R.size ((((one_cover a0).add (one_cover a1)).add (one_cover a2)).add (one_cover a3)) (by decide)
  have da0a4 : a0≠a4 := fun e => free4a (.inl (.inl (.inl e.symm)))
  have da1a4 : a1≠a4 := fun e => free4a (.inl (.inl (.inr e.symm)))
  have da2a4 : a2≠a4 := fun e => free4a (.inl (.inr e.symm))
  have da3a4 : a3≠a4 := fun e => free4a (.inr e.symm)
  obtain ⟨x3,hx3,free3x⟩ := has_extra pc ((one_cover x1).add (one_cover x2)) (by decide)
  have dx1x3 : x1≠x3 := fun e => free3x (.inl e.symm)
  have dx2x3 : x2≠x3 := fun e => free3x (.inr e.symm)
  obtain ⟨x4,hx4,free4x⟩ := has_extra pc (((one_cover x1).add (one_cover x2)).add (one_cover x3)) (by decide)
  have dx1x4 : x1≠x4 := fun e => free4x (.inl (.inl e.symm))
  have dx2x4 : x2≠x4 := fun e => free4x (.inl (.inr e.symm))
  have dx3x4 : x3≠x4 := fun e => free4x (.inr e.symm)
  apply list_circle (L:=[a0,v0,x0,v2,x1,a2,x3,a3,x4,a4,x2,v1,a1]) _ rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (R.ba _ ha0)
    · exact (R.bv _ hv0)
    · exact (R.bx _ hx0)
    · exact (R.bv _ hv2)
    · exact (R.bx _ (px _ hx1))
    · exact (R.ba _ ha2)
    · exact (R.bx _ (px _ hx3))
    · exact (R.ba _ ha3)
    · exact (R.bx _ (px _ hx4))
    · exact (R.ba _ ha4)
    · exact (R.bx _ (px _ hx2))
    · exact (R.bv _ hv1)
    · exact (R.ba _ ha1)
  · intro i hi
    rcases indices13 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea0v0
    · exact ev0x0
    · exact ex0v2
    · exact ev2x1
    · exact rich _ hx1 _ ha2
    · exact G.rsymm _ _ (rich _ hx3 _ ha2)
    · exact rich _ hx3 _ ha3
    · exact G.rsymm _ _ (rich _ hx4 _ ha3)
    · exact rich _ hx4 _ ha4
    · exact G.rsymm _ _ (rich _ hx2 _ ha4)
    · exact ex2v1
    · exact ev1a1
    · exact R.red _ _ ha1 ha0 (Ne.symm da0a1)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨(R.av.ne ha0 hv0),(R.ax.ne ha0 hx0),(R.av.ne ha0 hv2),(R.ax.ne ha0 (px _ hx1)),da0a2,(R.ax.ne ha0 (px _ hx3)),da0a3,(R.ax.ne ha0 (px _ hx4)),da0a4,(R.ax.ne ha0 (px _ hx2)),(R.av.ne ha0 hv1),da0a1⟩,⟨(R.vx.ne hv0 hx0),dv0v2,(R.vx.ne hv0 (px _ hx1)),(Ne.symm (R.av.ne ha2 hv0)),(R.vx.ne hv0 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv0)),(R.vx.ne hv0 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv0)),(R.vx.ne hv0 (px _ hx2)),dv0v1,(Ne.symm (R.av.ne ha1 hv0))⟩,⟨(Ne.symm (R.vx.ne hv2 hx0)),(fun e => nx0 (e.symm ▸ hx1)),(Ne.symm (R.ax.ne ha2 hx0)),(fun e => nx0 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha3 hx0)),(fun e => nx0 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha4 hx0)),(fun e => nx0 (e.symm ▸ hx2)),(Ne.symm (R.vx.ne hv1 hx0)),(Ne.symm (R.ax.ne ha1 hx0))⟩,⟨(R.vx.ne hv2 (px _ hx1)),(Ne.symm (R.av.ne ha2 hv2)),(R.vx.ne hv2 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv2)),(R.vx.ne hv2 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv2)),(R.vx.ne hv2 (px _ hx2)),(Ne.symm dv1v2),(Ne.symm (R.av.ne ha1 hv2))⟩,⟨(Ne.symm (R.ax.ne ha2 (px _ hx1))),dx1x3,(Ne.symm (R.ax.ne ha3 (px _ hx1))),dx1x4,(Ne.symm (R.ax.ne ha4 (px _ hx1))),dx1x2,(Ne.symm (R.vx.ne hv1 (px _ hx1))),(Ne.symm (R.ax.ne ha1 (px _ hx1)))⟩,⟨(R.ax.ne ha2 (px _ hx3)),da2a3,(R.ax.ne ha2 (px _ hx4)),da2a4,(R.ax.ne ha2 (px _ hx2)),(R.av.ne ha2 hv1),(Ne.symm da1a2)⟩,⟨(Ne.symm (R.ax.ne ha3 (px _ hx3))),dx3x4,(Ne.symm (R.ax.ne ha4 (px _ hx3))),(Ne.symm dx2x3),(Ne.symm (R.vx.ne hv1 (px _ hx3))),(Ne.symm (R.ax.ne ha1 (px _ hx3)))⟩,⟨(R.ax.ne ha3 (px _ hx4)),da3a4,(R.ax.ne ha3 (px _ hx2)),(R.av.ne ha3 hv1),(Ne.symm da1a3)⟩,⟨(Ne.symm (R.ax.ne ha4 (px _ hx4))),(Ne.symm dx2x4),(Ne.symm (R.vx.ne hv1 (px _ hx4))),(Ne.symm (R.ax.ne ha1 (px _ hx4)))⟩,⟨(R.ax.ne ha4 (px _ hx2)),(R.av.ne ha4 hv1),(Ne.symm da1a4)⟩,⟨(Ne.symm (R.vx.ne hv1 (px _ hx2))),(Ne.symm (R.ax.ne ha1 (px _ hx2)))⟩,(Ne.symm (R.av.ne ha1 hv1))⟩

theorem c13_two {a0 a1 x0 x1 v0 v1 v2 : Nat}
    (R : Regions G A V X 5)
    (pc : Picks 3 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ha0 : A a0) (ha1 : A a1)
    (da0a1 : a0≠a1)
    (hx0 : X x0) (hx1 : X x1)
    (nx0 : ¬P x0) (nx1 : ¬P x1)
    (dx0x1 : x0≠x1)
    (hv0 : V v0) (hv1 : V v1) (hv2 : V v2)
    (dv0v1 : v0≠v1) (dv0v2 : v0≠v2) (dv1v2 : v1≠v2)
    (ea0v0 : G.red a0 v0)
    (ev0x0 : G.red v0 x0)
    (ex0v2 : G.red x0 v2)
    (ev2x1 : G.red v2 x1)
    (ex1v1 : G.red x1 v1)
    (ev1a1 : G.red v1 a1) : Has n 13 G.red := by
  obtain ⟨a2,ha2,free2a⟩ := has_extra R.size ((one_cover a0).add (one_cover a1)) (by decide)
  have da0a2 : a0≠a2 := fun e => free2a (.inl e.symm)
  have da1a2 : a1≠a2 := fun e => free2a (.inr e.symm)
  obtain ⟨a3,ha3,free3a⟩ := has_extra R.size (((one_cover a0).add (one_cover a1)).add (one_cover a2)) (by decide)
  have da0a3 : a0≠a3 := fun e => free3a (.inl (.inl e.symm))
  have da1a3 : a1≠a3 := fun e => free3a (.inl (.inr e.symm))
  have da2a3 : a2≠a3 := fun e => free3a (.inr e.symm)
  obtain ⟨a4,ha4,free4a⟩ := has_extra R.size ((((one_cover a0).add (one_cover a1)).add (one_cover a2)).add (one_cover a3)) (by decide)
  have da0a4 : a0≠a4 := fun e => free4a (.inl (.inl (.inl e.symm)))
  have da1a4 : a1≠a4 := fun e => free4a (.inl (.inl (.inr e.symm)))
  have da2a4 : a2≠a4 := fun e => free4a (.inl (.inr e.symm))
  have da3a4 : a3≠a4 := fun e => free4a (.inr e.symm)
  obtain ⟨x2,hx2⟩ := first_at pc (by decide)
  obtain ⟨x3,hx3,free3x⟩ := has_extra pc (one_cover x2) (by decide)
  have dx2x3 : x2≠x3 := fun e => free3x e.symm
  obtain ⟨x4,hx4,free4x⟩ := has_extra pc ((one_cover x2).add (one_cover x3)) (by decide)
  have dx2x4 : x2≠x4 := fun e => free4x (.inl e.symm)
  have dx3x4 : x3≠x4 := fun e => free4x (.inr e.symm)
  apply list_circle (L:=[a0,v0,x0,v2,x1,v1,a1,x2,a2,x3,a3,x4,a4]) _ rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (R.ba _ ha0)
    · exact (R.bv _ hv0)
    · exact (R.bx _ hx0)
    · exact (R.bv _ hv2)
    · exact (R.bx _ hx1)
    · exact (R.bv _ hv1)
    · exact (R.ba _ ha1)
    · exact (R.bx _ (px _ hx2))
    · exact (R.ba _ ha2)
    · exact (R.bx _ (px _ hx3))
    · exact (R.ba _ ha3)
    · exact (R.bx _ (px _ hx4))
    · exact (R.ba _ ha4)
  · intro i hi
    rcases indices13 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea0v0
    · exact ev0x0
    · exact ex0v2
    · exact ev2x1
    · exact ex1v1
    · exact ev1a1
    · exact G.rsymm _ _ (rich _ hx2 _ ha1)
    · exact rich _ hx2 _ ha2
    · exact G.rsymm _ _ (rich _ hx3 _ ha2)
    · exact rich _ hx3 _ ha3
    · exact G.rsymm _ _ (rich _ hx4 _ ha3)
    · exact rich _ hx4 _ ha4
    · exact R.red _ _ ha4 ha0 (Ne.symm da0a4)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨(R.av.ne ha0 hv0),(R.ax.ne ha0 hx0),(R.av.ne ha0 hv2),(R.ax.ne ha0 hx1),(R.av.ne ha0 hv1),da0a1,(R.ax.ne ha0 (px _ hx2)),da0a2,(R.ax.ne ha0 (px _ hx3)),da0a3,(R.ax.ne ha0 (px _ hx4)),da0a4⟩,⟨(R.vx.ne hv0 hx0),dv0v2,(R.vx.ne hv0 hx1),dv0v1,(Ne.symm (R.av.ne ha1 hv0)),(R.vx.ne hv0 (px _ hx2)),(Ne.symm (R.av.ne ha2 hv0)),(R.vx.ne hv0 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv0)),(R.vx.ne hv0 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv0))⟩,⟨(Ne.symm (R.vx.ne hv2 hx0)),dx0x1,(Ne.symm (R.vx.ne hv1 hx0)),(Ne.symm (R.ax.ne ha1 hx0)),(fun e => nx0 (e.symm ▸ hx2)),(Ne.symm (R.ax.ne ha2 hx0)),(fun e => nx0 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha3 hx0)),(fun e => nx0 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha4 hx0))⟩,⟨(R.vx.ne hv2 hx1),(Ne.symm dv1v2),(Ne.symm (R.av.ne ha1 hv2)),(R.vx.ne hv2 (px _ hx2)),(Ne.symm (R.av.ne ha2 hv2)),(R.vx.ne hv2 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv2)),(R.vx.ne hv2 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv2))⟩,⟨(Ne.symm (R.vx.ne hv1 hx1)),(Ne.symm (R.ax.ne ha1 hx1)),(fun e => nx1 (e.symm ▸ hx2)),(Ne.symm (R.ax.ne ha2 hx1)),(fun e => nx1 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha3 hx1)),(fun e => nx1 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha4 hx1))⟩,⟨(Ne.symm (R.av.ne ha1 hv1)),(R.vx.ne hv1 (px _ hx2)),(Ne.symm (R.av.ne ha2 hv1)),(R.vx.ne hv1 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv1)),(R.vx.ne hv1 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv1))⟩,⟨(R.ax.ne ha1 (px _ hx2)),da1a2,(R.ax.ne ha1 (px _ hx3)),da1a3,(R.ax.ne ha1 (px _ hx4)),da1a4⟩,⟨(Ne.symm (R.ax.ne ha2 (px _ hx2))),dx2x3,(Ne.symm (R.ax.ne ha3 (px _ hx2))),dx2x4,(Ne.symm (R.ax.ne ha4 (px _ hx2)))⟩,⟨(R.ax.ne ha2 (px _ hx3)),da2a3,(R.ax.ne ha2 (px _ hx4)),da2a4⟩,⟨(Ne.symm (R.ax.ne ha3 (px _ hx3))),dx3x4,(Ne.symm (R.ax.ne ha4 (px _ hx3)))⟩,⟨(R.ax.ne ha3 (px _ hx4)),da3a4⟩,(Ne.symm (R.ax.ne ha4 (px _ hx4)))⟩

theorem c13_across {a0 a1 a2 x0 x1 x2 v0 v1 v2 : Nat}
    (R : Regions G A V X 5)
    (pc : Picks 3 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ha0 : A a0) (ha1 : A a1) (ha2 : A a2)
    (da0a1 : a0≠a1) (da0a2 : a0≠a2) (da1a2 : a1≠a2)
    (hx0 : X x0) (hx1 : X x1) (hx2 : P x2)
    (nx0 : ¬P x0) (nx1 : ¬P x1)
    (dx0x1 : x0≠x1)
    (hv0 : V v0) (hv1 : V v1) (hv2 : V v2)
    (dv0v1 : v0≠v1) (dv0v2 : v0≠v2) (dv1v2 : v1≠v2)
    (ea0x0 : G.red a0 x0)
    (ex0v2 : G.red x0 v2)
    (ev2x1 : G.red v2 x1)
    (ex1v1 : G.red x1 v1)
    (ev1a1 : G.red v1 a1)
    (ex2v0 : G.red x2 v0)
    (ev0a2 : G.red v0 a2) : Has n 13 G.red := by
  obtain ⟨a3,ha3,free3a⟩ := has_extra R.size (((one_cover a0).add (one_cover a1)).add (one_cover a2)) (by decide)
  have da0a3 : a0≠a3 := fun e => free3a (.inl (.inl e.symm))
  have da1a3 : a1≠a3 := fun e => free3a (.inl (.inr e.symm))
  have da2a3 : a2≠a3 := fun e => free3a (.inr e.symm)
  obtain ⟨a4,ha4,free4a⟩ := has_extra R.size ((((one_cover a0).add (one_cover a1)).add (one_cover a2)).add (one_cover a3)) (by decide)
  have da0a4 : a0≠a4 := fun e => free4a (.inl (.inl (.inl e.symm)))
  have da1a4 : a1≠a4 := fun e => free4a (.inl (.inl (.inr e.symm)))
  have da2a4 : a2≠a4 := fun e => free4a (.inl (.inr e.symm))
  have da3a4 : a3≠a4 := fun e => free4a (.inr e.symm)
  obtain ⟨x3,hx3,free3x⟩ := has_extra pc (one_cover x2) (by decide)
  have dx2x3 : x2≠x3 := fun e => free3x e.symm
  obtain ⟨x4,hx4,free4x⟩ := has_extra pc ((one_cover x2).add (one_cover x3)) (by decide)
  have dx2x4 : x2≠x4 := fun e => free4x (.inl e.symm)
  have dx3x4 : x3≠x4 := fun e => free4x (.inr e.symm)
  apply list_circle (L:=[a0,x0,v2,x1,v1,a1,x2,v0,a2,x3,a3,x4,a4]) _ rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (R.ba _ ha0)
    · exact (R.bx _ hx0)
    · exact (R.bv _ hv2)
    · exact (R.bx _ hx1)
    · exact (R.bv _ hv1)
    · exact (R.ba _ ha1)
    · exact (R.bx _ (px _ hx2))
    · exact (R.bv _ hv0)
    · exact (R.ba _ ha2)
    · exact (R.bx _ (px _ hx3))
    · exact (R.ba _ ha3)
    · exact (R.bx _ (px _ hx4))
    · exact (R.ba _ ha4)
  · intro i hi
    rcases indices13 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea0x0
    · exact ex0v2
    · exact ev2x1
    · exact ex1v1
    · exact ev1a1
    · exact G.rsymm _ _ (rich _ hx2 _ ha1)
    · exact ex2v0
    · exact ev0a2
    · exact G.rsymm _ _ (rich _ hx3 _ ha2)
    · exact rich _ hx3 _ ha3
    · exact G.rsymm _ _ (rich _ hx4 _ ha3)
    · exact rich _ hx4 _ ha4
    · exact R.red _ _ ha4 ha0 (Ne.symm da0a4)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨(R.ax.ne ha0 hx0),(R.av.ne ha0 hv2),(R.ax.ne ha0 hx1),(R.av.ne ha0 hv1),da0a1,(R.ax.ne ha0 (px _ hx2)),(R.av.ne ha0 hv0),da0a2,(R.ax.ne ha0 (px _ hx3)),da0a3,(R.ax.ne ha0 (px _ hx4)),da0a4⟩,⟨(Ne.symm (R.vx.ne hv2 hx0)),dx0x1,(Ne.symm (R.vx.ne hv1 hx0)),(Ne.symm (R.ax.ne ha1 hx0)),(fun e => nx0 (e.symm ▸ hx2)),(Ne.symm (R.vx.ne hv0 hx0)),(Ne.symm (R.ax.ne ha2 hx0)),(fun e => nx0 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha3 hx0)),(fun e => nx0 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha4 hx0))⟩,⟨(R.vx.ne hv2 hx1),(Ne.symm dv1v2),(Ne.symm (R.av.ne ha1 hv2)),(R.vx.ne hv2 (px _ hx2)),(Ne.symm dv0v2),(Ne.symm (R.av.ne ha2 hv2)),(R.vx.ne hv2 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv2)),(R.vx.ne hv2 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv2))⟩,⟨(Ne.symm (R.vx.ne hv1 hx1)),(Ne.symm (R.ax.ne ha1 hx1)),(fun e => nx1 (e.symm ▸ hx2)),(Ne.symm (R.vx.ne hv0 hx1)),(Ne.symm (R.ax.ne ha2 hx1)),(fun e => nx1 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha3 hx1)),(fun e => nx1 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha4 hx1))⟩,⟨(Ne.symm (R.av.ne ha1 hv1)),(R.vx.ne hv1 (px _ hx2)),(Ne.symm dv0v1),(Ne.symm (R.av.ne ha2 hv1)),(R.vx.ne hv1 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv1)),(R.vx.ne hv1 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv1))⟩,⟨(R.ax.ne ha1 (px _ hx2)),(R.av.ne ha1 hv0),da1a2,(R.ax.ne ha1 (px _ hx3)),da1a3,(R.ax.ne ha1 (px _ hx4)),da1a4⟩,⟨(Ne.symm (R.vx.ne hv0 (px _ hx2))),(Ne.symm (R.ax.ne ha2 (px _ hx2))),dx2x3,(Ne.symm (R.ax.ne ha3 (px _ hx2))),dx2x4,(Ne.symm (R.ax.ne ha4 (px _ hx2)))⟩,⟨(Ne.symm (R.av.ne ha2 hv0)),(R.vx.ne hv0 (px _ hx3)),(Ne.symm (R.av.ne ha3 hv0)),(R.vx.ne hv0 (px _ hx4)),(Ne.symm (R.av.ne ha4 hv0))⟩,⟨(R.ax.ne ha2 (px _ hx3)),da2a3,(R.ax.ne ha2 (px _ hx4)),da2a4⟩,⟨(Ne.symm (R.ax.ne ha3 (px _ hx3))),dx3x4,(Ne.symm (R.ax.ne ha4 (px _ hx3)))⟩,⟨(R.ax.ne ha3 (px _ hx4)),da3a4⟩,(Ne.symm (R.ax.ne ha4 (px _ hx4)))⟩

theorem c13_mixed {a0 a1 x0 x1 x2 v0 v1 v2 : Nat}
    (R : Regions G A V X 5)
    (pc : Picks 3 P) (px : ∀u,P u → X u)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (ha0 : A a0) (ha1 : A a1)
    (da0a1 : a0≠a1)
    (hx0 : X x0) (hx1 : X x1) (hx2 : P x2)
    (nx0 : ¬P x0) (nx1 : ¬P x1)
    (dx0x1 : x0≠x1)
    (hv0 : V v0) (hv1 : V v1) (hv2 : V v2)
    (dv0v1 : v0≠v1) (dv0v2 : v0≠v2) (dv1v2 : v1≠v2)
    (ea1v1 : G.red a1 v1)
    (ev1x1 : G.red v1 x1)
    (ex1v2 : G.red x1 v2)
    (ev2x0 : G.red v2 x0)
    (ex0v0 : G.red x0 v0)
    (ev0x2 : G.red v0 x2) : Has n 13 G.red := by
  obtain ⟨a2,ha2,free2a⟩ := has_extra R.size ((one_cover a0).add (one_cover a1)) (by decide)
  have da0a2 : a0≠a2 := fun e => free2a (.inl e.symm)
  have da1a2 : a1≠a2 := fun e => free2a (.inr e.symm)
  obtain ⟨a3,ha3,free3a⟩ := has_extra R.size (((one_cover a0).add (one_cover a1)).add (one_cover a2)) (by decide)
  have da0a3 : a0≠a3 := fun e => free3a (.inl (.inl e.symm))
  have da1a3 : a1≠a3 := fun e => free3a (.inl (.inr e.symm))
  have da2a3 : a2≠a3 := fun e => free3a (.inr e.symm)
  obtain ⟨a4,ha4,free4a⟩ := has_extra R.size ((((one_cover a0).add (one_cover a1)).add (one_cover a2)).add (one_cover a3)) (by decide)
  have da0a4 : a0≠a4 := fun e => free4a (.inl (.inl (.inl e.symm)))
  have da1a4 : a1≠a4 := fun e => free4a (.inl (.inl (.inr e.symm)))
  have da2a4 : a2≠a4 := fun e => free4a (.inl (.inr e.symm))
  have da3a4 : a3≠a4 := fun e => free4a (.inr e.symm)
  obtain ⟨x3,hx3,free3x⟩ := has_extra pc (one_cover x2) (by decide)
  have dx2x3 : x2≠x3 := fun e => free3x e.symm
  obtain ⟨x4,hx4,free4x⟩ := has_extra pc ((one_cover x2).add (one_cover x3)) (by decide)
  have dx2x4 : x2≠x4 := fun e => free4x (.inl e.symm)
  have dx3x4 : x3≠x4 := fun e => free4x (.inr e.symm)
  apply list_circle (L:=[a1,v1,x1,v2,x0,v0,x2,a0,x3,a2,x4,a3,a4]) _ rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (R.ba _ ha1)
    · exact (R.bv _ hv1)
    · exact (R.bx _ hx1)
    · exact (R.bv _ hv2)
    · exact (R.bx _ hx0)
    · exact (R.bv _ hv0)
    · exact (R.bx _ (px _ hx2))
    · exact (R.ba _ ha0)
    · exact (R.bx _ (px _ hx3))
    · exact (R.ba _ ha2)
    · exact (R.bx _ (px _ hx4))
    · exact (R.ba _ ha3)
    · exact (R.ba _ ha4)
  · intro i hi
    rcases indices13 hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea1v1
    · exact ev1x1
    · exact ex1v2
    · exact ev2x0
    · exact ex0v0
    · exact ev0x2
    · exact rich _ hx2 _ ha0
    · exact G.rsymm _ _ (rich _ hx3 _ ha0)
    · exact rich _ hx3 _ ha2
    · exact G.rsymm _ _ (rich _ hx4 _ ha2)
    · exact rich _ hx4 _ ha3
    · exact R.red _ _ ha3 ha4 da3a4
    · exact R.red _ _ ha4 ha1 (Ne.symm da1a4)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨(R.av.ne ha1 hv1),(R.ax.ne ha1 hx1),(R.av.ne ha1 hv2),(R.ax.ne ha1 hx0),(R.av.ne ha1 hv0),(R.ax.ne ha1 (px _ hx2)),(Ne.symm da0a1),(R.ax.ne ha1 (px _ hx3)),da1a2,(R.ax.ne ha1 (px _ hx4)),da1a3,da1a4⟩,⟨(R.vx.ne hv1 hx1),dv1v2,(R.vx.ne hv1 hx0),(Ne.symm dv0v1),(R.vx.ne hv1 (px _ hx2)),(Ne.symm (R.av.ne ha0 hv1)),(R.vx.ne hv1 (px _ hx3)),(Ne.symm (R.av.ne ha2 hv1)),(R.vx.ne hv1 (px _ hx4)),(Ne.symm (R.av.ne ha3 hv1)),(Ne.symm (R.av.ne ha4 hv1))⟩,⟨(Ne.symm (R.vx.ne hv2 hx1)),(Ne.symm dx0x1),(Ne.symm (R.vx.ne hv0 hx1)),(fun e => nx1 (e.symm ▸ hx2)),(Ne.symm (R.ax.ne ha0 hx1)),(fun e => nx1 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha2 hx1)),(fun e => nx1 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha3 hx1)),(Ne.symm (R.ax.ne ha4 hx1))⟩,⟨(R.vx.ne hv2 hx0),(Ne.symm dv0v2),(R.vx.ne hv2 (px _ hx2)),(Ne.symm (R.av.ne ha0 hv2)),(R.vx.ne hv2 (px _ hx3)),(Ne.symm (R.av.ne ha2 hv2)),(R.vx.ne hv2 (px _ hx4)),(Ne.symm (R.av.ne ha3 hv2)),(Ne.symm (R.av.ne ha4 hv2))⟩,⟨(Ne.symm (R.vx.ne hv0 hx0)),(fun e => nx0 (e.symm ▸ hx2)),(Ne.symm (R.ax.ne ha0 hx0)),(fun e => nx0 (e.symm ▸ hx3)),(Ne.symm (R.ax.ne ha2 hx0)),(fun e => nx0 (e.symm ▸ hx4)),(Ne.symm (R.ax.ne ha3 hx0)),(Ne.symm (R.ax.ne ha4 hx0))⟩,⟨(R.vx.ne hv0 (px _ hx2)),(Ne.symm (R.av.ne ha0 hv0)),(R.vx.ne hv0 (px _ hx3)),(Ne.symm (R.av.ne ha2 hv0)),(R.vx.ne hv0 (px _ hx4)),(Ne.symm (R.av.ne ha3 hv0)),(Ne.symm (R.av.ne ha4 hv0))⟩,⟨(Ne.symm (R.ax.ne ha0 (px _ hx2))),dx2x3,(Ne.symm (R.ax.ne ha2 (px _ hx2))),dx2x4,(Ne.symm (R.ax.ne ha3 (px _ hx2))),(Ne.symm (R.ax.ne ha4 (px _ hx2)))⟩,⟨(R.ax.ne ha0 (px _ hx3)),da0a2,(R.ax.ne ha0 (px _ hx4)),da0a3,da0a4⟩,⟨(Ne.symm (R.ax.ne ha2 (px _ hx3))),dx3x4,(Ne.symm (R.ax.ne ha3 (px _ hx3))),(Ne.symm (R.ax.ne ha4 (px _ hx3)))⟩,⟨(R.ax.ne ha2 (px _ hx4)),da2a3,da2a4⟩,⟨(Ne.symm (R.ax.ne ha3 (px _ hx4))),(Ne.symm (R.ax.ne ha4 (px _ hx4)))⟩,da3a4⟩

#print axioms Track.c13_three
#print axioms Track.c13_both
#print axioms Track.c13_bridge
#print axioms Track.c13_two
#print axioms Track.c13_across
#print axioms Track.c13_mixed
end WildCycles.Track
