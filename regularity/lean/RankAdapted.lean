import RankNilpotence

/-! The determinant-scaled slice identities. -/
noncomputable section
namespace HaefligerThurston.Rank.Weyl
open Matrix Module
variable {R J A M : Type} [CommRing A] [AddCommGroup M] [Module ℝ M]
    [DecidableEq R] [DecidableEq J] [Fintype J] {r : ℕ}
    (W : Weyl R J A M) (p : Pivot R J r)

lemma adapted_cyc (j : Other p.row) (b : Fin r) : Stable (W.adapted p j b) W.Z := by
  intro v hv
  rw [adapted,LinearMap.sum_apply]
  exact W.Z.sum_mem (fun i _ => W.coord_cyc _ (W.theta_cyc _ _ _ hv))

lemma adapted_bnd (j : Other p.row) (b : Fin r) : Stable (W.adapted p j b) W.B := by
  intro v hv
  rw [adapted,LinearMap.sum_apply]
  exact W.B.sum_mem (fun i _ => W.coord_bnd _ (W.theta_bnd _ _ _ hv))

lemma adapted_comm (j : Other p.row) (b : Fin r) : Commute (W.adapted p j b) (W.t p) := by
  apply Commute.sum_left
  intro i _
  exact (coefficient_commute _ _ _).mul_left (W.lowerComm p (p.row i) j 0).1

lemma cofactors (b c : Fin r) (v : M) :
    (∑ a, W.cofactor p b a (W.φ (W.y (p.row a) (p.col c)) v)) =
      if b=c then W.t p v else 0 := by
  have e := Matrix.ext_iff.mpr (Matrix.adjugate_mul (p.square W.y)) b c
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at e
  have ee := congrArg W.φ e
  rw [map_sum] at ee
  simp_rw [map_mul] at ee
  have t := LinearMap.congr_fun ee v
  rw [LinearMap.sum_apply] at t
  by_cases h : b=c
  · rw [ite_eq_left h,map_one,mul_one] at t
    rw [ite_eq_left h];exact t
  · rw [ite_eq_right h,map_zero,mul_zero,LinearMap.zero_apply] at t
    rw [ite_eq_right h];exact t

variable [Fintype R]

omit [Fintype R] in
lemma adapted_action (j k : Other p.row) (b c : Fin r) (v : M) :
    W.adapted p j b (W.C p k c v) =
      W.C p k c (W.adapted p j b v) + if j=k ∧ b=c then W.t p v else 0 := by
  have h (a : Fin r) : W.cofactor p b a (W.theta (p.row a) j.val 0 (W.C p k c v)) =
      W.C p k c (W.cofactor p b a (W.theta (p.row a) j.val 0 v)) +
      if j=k then W.cofactor p b a (W.φ (W.y (p.row a) (p.col c)) v) else 0 := by
    unfold C cofactor
    rw [W.action, map_add, as_functions (coefficient_commute _ _ _) _]
    simp only [Subtype.ext_iff]
    split <;> simp
  unfold adapted
  simp only [LinearMap.sum_apply,End.mul_apply,h,Finset.sum_add_distrib,map_sum]
  by_cases e : j=k
  · subst k
    simp only [ite_true,true_and,W.cofactors]
  · simp [e]

abbrev coords (i : Other p.row × Fin r) := W.C p i.1 i.2
abbrev diffs (i : Other p.row × Fin r) := W.adapted p i.1 i.2
def eliminate := W.B ⊔ discarded (W.C p)

lemma t_preserves : Stable (W.t p) (W.eliminate p) :=
  stable_cut (W.coord_bnd _) Finset.univ
    (X:=W.coords p) (fun _ _ => as_functions (coefficient_commute _ _ _))

def K := sat (W.t p) (W.eliminate p) (W.t_preserves p)

theorem survive_corner (h : ∃ z ∈ W.Z, ∀ m : ℕ, (W.t p)^[m] z ∉ W.B) :
    ∃ z ∈ W.Z, z ∉ W.K p := by
  have initial : ∃ z ∈ W.Z, z ∉ sat (W.t p) W.B (W.coord_bnd _) := by
    obtain ⟨z,hz,e⟩ := h
    exact ⟨z,hz,by rintro ⟨m,w⟩; exact e m w⟩
  have e (i j : Other p.row × Fin r) (v : M) :
      W.diffs p i (W.coords p j v) =
        W.coords p j (W.diffs p i v) + if i=j then W.t p v else 0 := by
    simpa only [Prod.ext_iff] using W.adapted_action p i.1 j.1 i.2 j.2 v
  obtain ⟨x,hx,hout⟩ := scaled_subspace W.B W.Z (W.t p) (W.coords p) (W.diffs p)
    (fun i v => by simpa using e i i v)
    (fun i => as_functions (W.adapted_comm p i.1 i.2))
    (fun _ => as_functions (coefficient_commute _ _ _))
    (fun _ _ => as_functions (coefficient_commute _ _ _))
    (fun i j ne v => by simpa [ne] using e i j v)
    (fun i => W.coord_bnd _) (fun i => W.adapted_bnd p i.1 i.2)
    (fun i => W.adapted_cyc p i.1 i.2) (fun i => W.adapted_nil p i.1 i.2)
    (W.coord_bnd _) initial Finset.univ
  exact ⟨x,hx,by rintro ⟨m,u⟩;exact hout m u⟩
end HaefligerThurston.Rank.Weyl
