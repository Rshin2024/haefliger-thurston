import HigherRealTorusMotion

/-! Taylor remainder bounds on every fixed bounded set, without
requiring a compactly supported velocity. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Evaluation.Field ι} {f : Fun ι}
  {r m n : ℕ} {z t H A B : ℝ} (Φ : Flow z X)

lemma reach (hz : Small z X) (hX : ∀ i, All H r m A (X i))
    (ht : t ∈ Icc (0:ℝ) 1) {x : Space ι} (hx : ‖x‖ ≤ B) :
    ‖Φ.map t x‖ ≤ B + Fintype.card ι * A := by
  have he (s : ℝ) : ‖(-z) • vector X (Φ.map s x)‖ ≤ Fintype.card ι * A := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    apply (mul_le_of_le_one_left (norm_nonneg _) hz.unit).trans
    apply vector_norm
    intro i
    rw [vector_value,Real.norm_eq_abs]
    exact (hX i _).base
  have h := Prefix.Torus.span_bound (fun s => Φ.velocity s x) (fun s _ => he s) ht
  rw [Φ.start] at h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h hx).trans_eq (add_comm _ _))

theorem bounded_remainder {K₀ : ℝ} (hz : Small z X) (hH : 1 ≤ H)
    (hA : 0 ≤ A) (hX : ∀ i, All H (r+n) (m+n+1) A (X i))
    (hf : ∀ y : Space ι, ‖y‖ ≤ K₀ + Fintype.card ι * A → At H (r+n) (m+n) B f y) :
    ∀ x : Space ι, ‖x‖ ≤ K₀ → At H r m (|z|^n * flowCost ι r A (opCost ι A B r n))
      (Φ.pull f 1 - taylor (Smooth.chart ι) (K ι z) n X f) x := by
  obtain ⟨U,hu,hd⟩ := hz.first
  have hu' (j : ι) (x : Space ι) : At H r (m+1) A (X j) x :=
    ((hX j x).down (by omega)).spend hH (by omega)
  intro x hx l hl
  rw [mul_assoc]
  apply Φ.taylor_bound
  intro s hs
  have q := op_at (r:=r) (m:=m) (n:=n) hH
    (fun i => (hX i _).spend hH (by omega)) (hf _ (reach Φ hz hX hs hx))
  have k := Φ.jac_below hH hz.unit hA hu hd hu' x s hs
  have hn := height_nn ι hA r
  cases r with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    rw [List.length_nil, Nat.zero_sub, pow_zero, mul_one, flowCost, Map.cost, mul_one]
    exact q.base
  | succ r =>
    exact Map.compose (Y:=Φ.stage s) hH hn q
      (k.jac.weaken hH le_rfl (by omega)) l hl

end HaefligerThurston.TorusCalc
