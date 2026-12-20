import CutCommutators

/-! Support for an arbitrary additive coefficient group. In the
residual every output has lower old height minus cut length. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

def over (M : Type) [AddCommGroup M] (P : I → Prop) : AddSubgroup (I →₀ M) where
  carrier := {x | ∀ i, ¬P i → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' v w i e := by rw [Finsupp.add_apply,v i e,w i e,add_zero]
  neg_mem' v i e := by rw [Finsupp.neg_apply,v i e,neg_zero]

lemma over_iff {x : I →₀ M} {P : I → Prop} : x ∈ over M P ↔ ∀ i∈x.support, P i := by
  constructor
  · intro a i e
    by_contra h
    exact mem_support_iff.mp e (a i h)
  · intro a i e
    by_contra h
    exact e (a i (mem_support_iff.mpr h))

lemma over_one {P : I → Prop} (z : M) (h : P i) : single i z ∈ over M P := by
  intro j hj
  exact single_eq_of_ne (fun e => hj (e.symm ▸ h))

lemma over_image {P : I → Prop} {x : I →₀ M} (a : x ∈ over M P)
    {J : Type} {R : J → Prop} (f : (I →₀ M) →+ (J →₀ N))
    (u : ∀ i, P i → ∀ z, f (single i z) ∈ over N R) : f x ∈ over N R := by
  apply each_mem
  exact fun i hi => u i (over_iff.mp a _ hi) _

def prior (h : I → ℕ) (p q : All B I) := h q.2 + p.1.length < h p.2 + q.1.length

lemma new_cut (l : List B) (i : I) (b : B) : prior h (l,i) (b::l,i) := by
  simp [prior]

lemma off (W : Left L M) (X : Matrix L h) (i : I) (l : List B) (z : M) :
    line l (sign _ l.length (W.attach (X.row i) z)) ∈ over M (prior h (l,i)) := by
  rw [sign_natural]
  apply sign_mem
  apply each_mem
  intro j hmem
  rw [line_one]
  apply over_one
  have t : j ∈ (X.row i).support := by
    apply mem_support_iff.mpr
    intro c
    exact mem_support_iff.mp hmem (by rw [W.attach_apply,c,map_zero,AddMonoidHom.zero_apply])
  exact Nat.add_lt_add_right (low_iff.mp (X.small i) _ t) _

lemma extra {q : All B I} (l : List B) (i : I) (b : B)
    (t : prior h (l,i) q) : prior h (l,i) (b::q.1,q.2) := by
  dsimp only [prior,List.length_cons] at *
  omega

end HaefligerThurston.Cut
