import PrefixForward
/-!
# The nonstationary estimate in the cube convention

We use a sharp output projection because the transport tail is uniform
in the transition multiplier. The sharp derivative bound on the output
then follows from its own finite bandwidth and coefficient bounds.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L T A B M : ℝ}
  {F : Field ι} {d : ℕ}

def euclid (ι : Type) [Fintype ι] (L : ℝ) := Real.sqrt (Fintype.card ι) * L

omit [DecidableEq ι] in
lemma euclid_one [Nonempty ι] (hl : 1 ≤ L) : 1 ≤ euclid ι L := by
  have h : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr h) hl

omit [DecidableEq ι] in
lemma euclid_bound {k : ι → ℤ} (h : ‖k‖ ≤ L) : ‖freq k‖ ≤ euclid ι L := by
  have e (i : ι) : ‖freq k i‖^2 ≤ L^2 := by
    change ‖(k i:ℝ)‖^2 ≤ L^2
    rw [Int.norm_cast_real]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm k i).trans h) _
  have hl := (norm_nonneg _).trans h
  rw [EuclideanSpace.norm_eq,euclid]
  apply (Real.sqrt_le_sqrt (Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => e i))).trans
  rw [Finset.card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq hl]

omit [DecidableEq ι] in
lemma Cube.mono (h : Cube L F) (e : L ≤ T) : Cube T F :=
  ⟨h.toRegular,fun i k hk => h.vanish i k (e.trans_lt hk)⟩

omit [DecidableEq ι] in
lemma Cube.trig (h : Cube L F) (i : ι) : Trig (euclid ι L) (col F i) :=
  ⟨col_cont h.smooth.continuous i,col_per h.toRegular i,
    fun k hk => h.vanish i k (lt_of_not_ge (mt euclid_bound hk.not_ge))⟩

def boxCut (ι : Type) [Fintype ι] [DecidableEq ι] (ht : 0 ≤ T) : Cutoff ι T where
  χ k := if k ∈ box ι (2*T) then 1 else 0
  core k hk := ite_eq_left (mem_box (hk.trans (by linarith)))
  outer k hk := ite_eq_right hk
  bound k := by split <;> simp

lemma col_select (ht : 0 ≤ T) (F : Field ι) (i : ι) :
    col (select (2*T) F) i = (boxCut ι ht).truncate (col F i) := by
  rw [select,col_synth (modes_real F)]
  funext x
  apply Finset.sum_congr rfl
  intro k hk
  change modes F i k * char (freq k) x = ((if k ∈ box ι (2*T) then 1 else 0) *
    modes F i k) * char (freq k) x
  rw [ite_eq_left hk,one_mul]

def tailFactor (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A B L T : ℝ) :=
  (Lift.price ι d * 2 * 6^Fintype.card ι) * A^(7*d+Fintype.card ι+1) *
    (euclid ι L)^Fintype.card ι * T⁻¹^(d-0-Fintype.card ι) * (1+B)

lemma transport [Nonempty ι] (Y : Lift (standard ι)) (hl : 1 ≤ L) (ha : 1 ≤ A)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (hd : Fintype.card ι < d) (hh : Evaluation.Frechet (d+1) B Y.moved)
    (hf : Cube L F) (hM : Small M F) (hsep : 2*A*euclid ι L ≤ T) :
    Near (Fintype.card ι * (tailFactor ι d A B L T * M)) (forward Y F)
      (select (2*T) (forward Y F)) := by
  have h₀ := euclid_one (ι:=ι) hl
  have ht : 0 ≤ T := (by positivity : 0 ≤ 2*A*euclid ι L).trans hsep
  have hc (i : ι) (x) : ‖col F i x‖ ≤ M := by
    rw [col_apply,Complex.norm_real]
    exact (PiLp.norm_apply_le _ _).trans (hM x)
  intro x
  apply Evaluation.vector_norm;intro i
  have e := Y.transport h₀ ha hb hm h₁ h₂ (s:=0) (d:=d) (by omega) hh hf.trig hc
    (boxCut ι ht) hsep i x 0 le_rfl
  rw [norm_iteratedFDeriv_zero,←col_forward,←col_select,Pi.sub_apply,col_apply,col_apply,
    ←Complex.ofReal_sub,Complex.norm_real] at e
  exact e

end HaefligerThurston.Prefix.Torus
