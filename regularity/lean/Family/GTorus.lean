import Family.GAffine

/-! The alternating pair of affine transport triangles for commuting permutations. -/
noncomputable section
namespace HTFamily.G
variable {d : ℕ}
open FiniteOrderTools Strip

private theorem torus_outer {f g : D d} {t u : J d 2}
    (h : Affine (tri f g) t) (h' : Affine (tri g f) u) :
    (joint d).face (k := 1) 2 t = (joint d).face (k := 1) 0 u := by
  refine (h.pull (j := 1) (2 : Fin 3).succAbove).eq_of_right
    (h'.pull (j := 1) (0 : Fin 3).succAbove) g ?_
  exact Fin.forall_fin_two.mpr ⟨rfl, (one_mul g).symm⟩

private theorem triangle_boundary (t : J d 2) :
    (joint d).d 1 ((joint d).gen t) =
      (joint d).gen ((joint d).face (k := 1) 0 t) +
        (-(joint d).gen ((joint d).face (k := 1) 1 t) + (joint d).gen ((joint d).face (k := 1) 2 t)) := by
  rw [Obj.d_gen (k := 1) (joint d) t, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, pow_succ, pow_zero, mul_neg_one, neg_neg,
    neg_smul, one_smul]
  rfl

/-- Opposite outer faces agree by a common right factor. Commutation identifies the diagonals. -/
theorem torus_cycle {f g : D d} {t u : J d 2}
    (h : Affine (tri f g) t) (h' : Affine (tri g f) u) (hc : f*g = g*f) :
    (joint d).d 1 ((joint d).gen t - (joint d).gen u) = 0 := by
  have mid : (joint d).face (k := 1) 1 t = (joint d).face (k := 1) 1 u := by
    refine (h.pull (j := 1) (1 : Fin 3).succAbove).eq_of_right
      (h'.pull (j := 1) (1 : Fin 3).succAbove) 1 ?_
    exact Fin.forall_fin_two.mpr ⟨hc.trans (mul_one (g*f)).symm, (mul_one (1 : D d)).symm⟩
  rw [map_sub, triangle_boundary, triangle_boundary, sub_eq_zero, torus_outer h h',
    torus_outer h' h, mid]
  ac_rfl

end HTFamily.G
