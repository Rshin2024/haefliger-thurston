import Disproof.MDefs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# A real cocycle detects a nontorsion two-bar class

Only the triples in the proposed filling need uniform bounds. The cocycle
is evaluated on the actual sequence-valued bar generators.
-/

noncomputable section
namespace HTNegative.M

private def evalTwo (ω : Maps → Maps → ℝ) : ((Maps × Maps) →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun x => (smulAddHom ℤ ℝ).flip (ω x.1 x.2)

private lemma evalTwo_single (ω : Maps → Maps → ℝ) (a b : Maps) :
    evalTwo ω (Finsupp.single (a,b) (1:ℤ)) = ω a b := by
  rw [evalTwo, Finsupp.liftAddHom_apply_single, AddMonoidHom.flip_apply,
    smulAddHom_apply, one_smul]

/-- A filling of a nonzero multiple contradicts the cocycle evaluation. -/
theorem obstruction {k m : ℕ} (hm : 0 < m) (w : Fin k → ℤ) (F G : Maps)
    (ω : Maps → Maps → ℝ)
    (hω : ∀ f g h : Maps, uniformD f → uniformD g → uniformD h →
      ω f g + ω (f*g) h = ω f (g*h) + ω g h)
    (hne : ω F G ≠ ω G F) (a b d : Fin k → Maps)
    (hu : ∀ i, uniformD (a i) ∧ uniformD (b i) ∧ uniformD (d i))
    (he : (m:ℤ) • (Finsupp.single (F,G) (1:ℤ) - Finsupp.single (G,F) 1) =
      ∑ i, w i • (Finsupp.single (b i,d i) (1:ℤ) -
        Finsupp.single (a i * b i,d i) 1 +
        Finsupp.single (a i,b i * d i) 1 - Finsupp.single (a i,b i) 1)) : False := by
  have hb (i : Fin k) :
      ω (b i) (d i) - ω (a i * b i) (d i) + ω (a i) (b i * d i) - ω (a i) (b i) = 0 := by
    rw [sub_add_eq_add_sub, add_comm (ω (b i) (d i)),
      ← hω _ _ _ (hu i).1 (hu i).2.1 (hu i).2.2, add_sub_cancel_right, sub_self]
  have ht := congrArg (evalTwo ω) he
  simp only [map_zsmul, map_sum, map_sub, map_add, evalTwo_single, hb, smul_zero,
    Finset.sum_const_zero] at ht
  rw [zsmul_eq_mul, Int.cast_natCast] at ht
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (sub_ne_zero.mpr hne) ht

/-- An ordinary filling has a natural control bound and multiplier one. -/
lemma bounds_torsion {f g : D} (h : Bounds f g) : Torsion f g := by
  obtain ⟨k,C,a,b,d,w,hu,he⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_ge C
  have up {u : D} (h : ctrl C u) : ctrl n u :=
    ⟨h.1.mono hn hn, h.2.mono hn hn⟩
  refine ⟨k,w,1,n,Nat.zero_lt_one,a,b,d,fun i =>
    ⟨up (hu i).1, up (hu i).2.1, up (hu i).2.2⟩, ?_⟩
  simpa only [Nat.cast_one, one_smul] using he

end HTNegative.M
