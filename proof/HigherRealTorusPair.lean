import HigherRealTorusZone

/-! Transport of local Laurent contractions using chart identities at
the single-coefficient level. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Finsupp WeightedCE WeightedCE.Grading WeightedJets

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
  {B : Chart ι R} {S U V : Submodule ℚ (ι → R)} {s : Closed B S}
  {I K : Ideal R} {n : ℕ}

lemma local_induction {Q : Total B → Prop} {z : Total B} (hz : z ∈ localFields B I)
    (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x+y))
    (single : ∀ i (x : ι → R), x ∈ Jets.fields ι I → Q (atom B i x)) : Q z := by
  have he : ∑ i ∈ (series B z).support, atom B i (series B z i).val = z := Finsupp.sum_single _
  rw [← he]
  exact Finset.sum_induction _ _ add zero (fun i _ => single i _ ((local_iff B I z).mp hz i))

lemma atom_local (B : Chart ι R) {x : ι → R} (h : x ∈ Jets.fields ι I) (i : ℤ) :
    atom B i x ∈ localFields B I := by
  intro j
  rw [entries_atom]
  exact term_mem I (h j) _

structure Pair (s : Closed B S) (U V : Submodule ℚ (ι → R)) (I K : Ideal R) where
  f : (ι → R) →ₗ[ℚ] ι → R
  g : (ι → R) →ₗ[ℚ] S
  into : ∀ x ∈ S, x ∈ U → f x ∈ Jets.fields ι I
  back : ∀ x ∈ Jets.fields ι K, (g x).val ∈ V
  fixed : ∀ x ∈ S, x ∈ U → (g (f x)).val = x
  lieF : ∀ x ∈ S, x ∈ U → ∀ y ∈ S, y ∈ U →
    f (vfBracket B x y) = vfBracket B (f x) (f y)
  lieG : ∀ x ∈ Jets.fields ι K, ∀ y ∈ Jets.fields ι K,
    (g (vfBracket B x y)).val = vfBracket B (g x).val (g y).val

namespace Pair
variable (P : Pair s U V I K)

lemma land_in : ∀ x ∈ Loop.zone s U, Loop.toFull s P.f x ∈ localFields B I := by
  intro x hx
  refine Loop.zone_induction s (Q:=fun z => Loop.toFull s P.f z ∈ localFields B I)
    hx ?_ ?_ ?_
  · rw [map_zero];exact Submodule.zero_mem _
  · intro _ _ a b;rw [map_add];exact Submodule.add_mem _ a b
  · intro i u hu
    rw [Loop.toFull_pure]
    exact atom_local _ (P.into _ u.property hu) _

lemma land_out : ∀ y ∈ localFields B K, Loop.ofFull s P.g y ∈ Loop.zone s V := by
  intro y hy
  refine local_induction (Q:=fun z => Loop.ofFull s P.g z ∈ Loop.zone s V)
    hy ?_ ?_ ?_
  · rw [map_zero];exact Submodule.zero_mem _
  · intro _ _ a b;rw [map_add];exact Submodule.add_mem _ a b
  · intro i u hu
    rw [Loop.ofFull_pure]
    exact Loop.pure_mem _ _ (P.back _ hu)

lemma loop_fixed : ∀ x ∈ Loop.zone s U, Loop.ofFull s P.g (Loop.toFull s P.f x) = x := by
  intro x hx
  refine Loop.zone_induction s
    (Q:=fun z => Loop.ofFull s P.g (Loop.toFull s P.f z) = z) hx ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · intro _ _ a b;rw [map_add,map_add,a,b]
  · intro i u hu
    rw [Loop.toFull_pure,Loop.ofFull_pure]
    exact congrArg _ (Subtype.ext (P.fixed _ u.property hu))

lemma lie_in : LieOn (Loop.toFull s P.f) (Loop.zone s U) := by
  intro x hx y hy
  apply sub_eq_zero.mpr
  let t := Loop.toFull s P.f
  refine Loop.zone_induction s (Q:=fun v => ⁅t v,t y⁆ = t ⁅v,y⁆) hx ?_ ?_ ?_
  · simp
  · intro _ _ a b; rw [map_add,add_lie,add_lie,map_add,a,b]
  · intro i u hu
    refine Loop.zone_induction s
      (Q:=fun v => ⁅t (Loop.pure s i u),t v⁆ = t ⁅Loop.pure s i u,v⁆) hy ?_ ?_ ?_
    · simp
    · intro _ _ a b; rw [map_add,lie_add,lie_add,map_add,a,b]
    · intro j v hv
      unfold t
      rw [Loop.toFull_pure,Loop.toFull_pure,Loop.lie_pure,Loop.toFull_pure,atom_lie]
      exact congrArg _ (P.lieF _ u.property hu _ v.property hv).symm

lemma lie_out : LieOn (Loop.ofFull s P.g) (localFields B K) := by
  intro x hx y hy
  apply sub_eq_zero.mpr
  let t := Loop.ofFull s P.g
  refine local_induction (Q:=fun v => ⁅t v,t y⁆ = t ⁅v,y⁆) hx ?_ ?_ ?_
  · simp
  · intro _ _ a b; rw [map_add,add_lie,add_lie,map_add,a,b]
  · intro i u hu
    refine local_induction
      (Q:=fun v => ⁅t (atom B i u),t v⁆ = t ⁅atom B i u,v⁆) hy ?_ ?_ ?_
    · simp
    · intro _ _ a b; rw [map_add,lie_add,lie_add,map_add,a,b]
    · intro j v hv
      unfold t
      rw [Loop.ofFull_pure,Loop.ofFull_pure,atom_lie,Loop.ofFull_pure,Loop.lie_pure]
      exact congrArg _ (Subtype.ext (P.lieG _ hu _ hv).symm)

include P in
theorem transfer (h : UniformLocal (weights B) (localFields B I) (localFields B K) n) :
    UniformLocal (Loop.grading s) (Loop.zone s U) (Loop.zone s V) n :=
  (Loop.toFull_graded s P.f).uniform (Loop.ofFull_graded s P.g) P.lie_in P.lie_out
    P.land_in P.land_out P.loop_fixed h

end Pair
end HaefligerThurston.TorusJets
