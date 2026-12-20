import RankPivot

/-! The unlocalized input to the rank argument. All operator identities
are identities on chains. Here a+1 is the current exponent. -/
noncomputable section
namespace HaefligerThurston.Rank
open Module Matrix

variable {R J M A : Type} {r : ℕ} [CommRing A] [AddCommGroup M] [Module ℝ M]

lemma cofactors_commute (φ : A →+* End ℝ M) (D : End ℝ M) (Y : Matrix (Fin r) (Fin r) A)
    (h : ∀ i j, Commute D (φ (Y i j))) :
    Commute D (φ Y.det) ∧ ∀ i j, Commute D (φ (Y.adjugate i j)) := by
  let S := (Subring.centralizer {D}).comap φ
  have e (a : A) : a ∈ S ↔ Commute D (φ a) := by
    simp only [S,Subring.mem_comap,Subring.mem_centralizer_iff,Set.mem_singleton_iff,
      forall_eq,Commute,SemiconjBy]
  let P : Matrix (Fin r) (Fin r) S := of fun i j => ⟨Y i j,(e _).mpr (h i j)⟩
  have hp : S.subtype.mapMatrix P = Y := Matrix.ext fun _ _ => rfl
  constructor
  · apply (e _).mp
    have eq := S.subtype.map_det P
    rw [hp] at eq
    rw [←eq]
    exact P.det.property
  · intro i j
    apply (e _).mp
    have eq := S.subtype.map_adjugate P
    rw [hp] at eq
    rw [←eq]
    exact (P.adjugate i j).property

lemma coefficient_commute (φ : A →+* End ℝ M) (a b : A) :
    Commute (φ a) (φ b) := (Commute.all a b).map φ

lemma as_functions {a b : End ℝ M} (h : Commute a b) : Function.Commute a b :=
  fun x => LinearMap.congr_fun h.eq x

lemma as_operators {a b : End ℝ M} (h : Function.Commute a b) : Commute a b :=
  LinearMap.ext h

/-- No minors, projectors, or assumptions on surviving classes. -/
structure Weyl (R J A M : Type) [DecidableEq R] [DecidableEq J] [Fintype J]
    [CommRing A] [AddCommGroup M] [Module ℝ M] where
  B : Submodule ℝ M
  Z : Submodule ℝ M
  φ : A →+* End ℝ M
  y : R → J → A
  deriv : R → J → End ℝ M
  theta : R → R → ℕ → End ℝ M
  coord_cyc : ∀ a, Stable (φ a) Z
  coord_bnd : ∀ a, Stable (φ a) B
  deriv_bnd : ∀ j b, Stable (deriv j b) B
  theta_cyc : ∀ i j a, Stable (theta i j a) Z
  theta_bnd : ∀ i j a, Stable (theta i j a) B
  right : ∀ i j b c v, deriv j b (φ (y i c) v) =
    φ (y i c) (deriv j b v) - if i=j ∧ b=c then v else 0
  action : ∀ i j a k b v, theta i j a (φ (y k b) v) =
    φ (y k b) (theta i j a v) + if j=k then φ (y i b) v else 0
  same_column : ∀ i k j, i ≠ j → k ≠ j → Commute (theta i j 0) (theta k j 0)
  nil : ∀ i j, i ≠ j → LocNil (theta i j 0)
  cartan : ∀ z ∈ Z, ∀ i j a, theta i j a z +
    (∑ b, deriv j b (φ (y i b) z)) ∈ B

variable [DecidableEq R] [DecidableEq J] [Fintype J]

namespace Weyl
variable (W : Weyl R J A M) (p : Pivot R J r)

abbrev t := scalarMinor W.φ W.y p
abbrev C (i : Other p.row) (b : Fin r) := W.φ (W.y i.val (p.col b))
abbrev Y (i : Other p.row) (b : Other p.col) := W.φ (W.y i.val b.val)
abbrev cofactor (b a : Fin r) := W.φ ((p.square W.y).adjugate b a)

lemma lowerComm (i : R) (j : Other p.row) (a : ℕ) :
    Commute (W.theta i j.val a) (W.t p) ∧
      ∀ u v, Commute (W.theta i j.val a) (W.cofactor p u v) := by
  apply cofactors_commute
  intro u v
  apply as_operators
  intro x
  rw [Pivot.entry,W.action,ite_eq_right (Ne.symm (j.property u)),add_zero]

lemma derivComm (i : Other p.row) (b : J) :
    Commute (W.deriv i.val b) (W.t p) := by
  have h (u v : Fin r) : Commute (W.deriv i.val b) (W.φ (p.square W.y u v)) := by
    apply as_operators
    intro x
    rw [Pivot.entry,W.right,ite_eq_right (fun e => i.property u e.1),sub_zero]
  exact (cofactors_commute _ _ _ h).1

end Weyl
end HaefligerThurston.Rank
