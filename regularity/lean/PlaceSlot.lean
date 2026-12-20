import PlaceScale

/-!
# The actual slot maps and conjugation homomorphisms

Each chart consists of a linear scaling, a compactly supported address
mover and another linear scaling. On the working rectangle it has an
explicit formula. The moved support fits in the output thin box.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Set Metric Real

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {L d q K r : ℝ} {z : Space D P}

def window (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (K r : ℝ) :=
  closedBall (0:ℝ) r ×ˢ closedBall (0:D × P) K

def room (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (K L : ℝ) : Set (Space D P) :=
  regroup D P ⁻¹' ThinArray.box (ℝ × D) P L K

def chart (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K L d q : ℝ) : Equiv.Perm (Space D P) :=
  (scaling D P (-d)).toEquiv.trans
    ((mover (D × P) K (exp (-d)*q)).val.trans (scaling D P (-L)).toEquiv)

def transform (K L d q : ℝ) : Diff (Space D P) ≃* Diff (Space D P) :=
  ((linearChange (scaling D P (-d))).trans (MulAut.conj (mover _ K (exp (-d)*q)))).trans
    (linearChange (scaling D P (-L)))

lemma chart_def (K L d q : ℝ) (z : Space D P) :
    chart D P K L d q z =
      scaling D P (-L) (act (mover _ K (exp (-d)*q)) (scaling D P (-d) z)) := rfl

lemma transform_def (K L d q : ℝ) (g : Diff (Space D P)) :
    transform K L d q g = linearChange (scaling D P (-L))
      (mover _ K (exp (-d)*q) * linearChange (scaling D P (-d)) g *
        (mover _ K (exp (-d)*q))⁻¹) := rfl

lemma transform_chart (K L d q : ℝ) (g : Diff (Space D P)) (z : Space D P) :
    act (transform K L d q g) (chart D P K L d q z) = chart D P K L d q (act g z) := by
  change chart D P K L d q (act g ((chart D P K L d q).symm (chart D P K L d q z))) = _
  rw [Equiv.symm_apply_apply]

lemma transformed_support (K L d q : ℝ) {g : Diff (Space D P)} {U V : Set (Space D P)}
    (hg : Fixes U g) (he : MapsTo (chart D P K L d q) U V) :
    Fixes V (transform K L d q g) := by
  intro p hp
  obtain ⟨x,rfl⟩ := (chart D P K L d q).surjective p
  rw [transform_chart,hg x (fun hx => hp (he hx))]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] [NormedSpace ℝ D] [NormedSpace ℝ P] in
lemma in_window (hz : z ∈ window D P K r) :
    |z.1| ≤ r ∧ ‖z.2.1‖ ≤ K ∧ ‖z.2.2‖ ≤ K := by
  have h := mem_closedBall_zero_iff.mp hz.2
  rw [Prod.norm_def] at h
  exact ⟨by rw [← Real.norm_eq_abs]; exact mem_closedBall_zero_iff.mp hz.1,
    le_of_max_le_left h,le_of_max_le_right h⟩

lemma scale_in_work (hd : 0 ≤ d) (hr : r ≤ 1/2) :
    MapsTo (scaling D P (-d)) (window D P K r) (work (D × P) K) := by
  intro z hz
  obtain ⟨hx,hy,hp⟩ := in_window hz
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  rw [scaling_apply]
  constructor
  · rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hx.trans hr)
  · rw [mem_closedBall_zero_iff,Prod.norm_def,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact (max_le ((mul_le_of_le_one_left (norm_nonneg _) he).trans hy) hp).trans (le_abs_self _)

lemma chart_formula (L : ℝ) (hd : 0 ≤ d) (hq : 0 ≤ q) (hr : r ≤ 1/2)
    (hz : z ∈ window D P K r) :
    chart D P K L d q z = (shift L d q z.1,exp (-(L+d)) • z.2.1,z.2.2) := by
  rw [chart_def,mover_on (mul_nonneg (exp_pos _).le hq) (scale_in_work hd hr hz),
    scaling_apply,scaling_apply]
  change (shift L d q z.1,exp (-L) • exp (-d) • z.2.1,z.2.2) = _
  rw [← mul_smul,← exp_add,neg_add]

lemma chart_room (L : ℝ) (hd : 0 ≤ d) (hq : 0 ≤ q) (hr : r ≤ 1/2)
    (hK : 1 ≤ K) : MapsTo (chart D P K L d q) (window D P K r) (room D P K L) := by
  intro z hz
  have hu := scale_in_work hd hr hz
  have hv : |exp (-d) * z.1| < 1 :=
    (work_first hu).trans_lt (by norm_num)
  have ht := travel_near hv (mul_nonneg (exp_pos (-d)).le hq)
  obtain ⟨_,hy,hp⟩ := in_window hz
  rw [chart_formula L hd hq hr hz]
  change ((shift L d q z.1,exp (-(L+d)) • z.2.1),z.2.2) ∈ ThinArray.box _ _ _ _
  rw [ThinArray.box_iff,Prod.norm_def,shift,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),
    norm_smul,Real.norm_of_nonneg (exp_pos _).le,neg_add,exp_add,mul_assoc]
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  exact ⟨max_le (mul_le_mul_of_nonneg_left (ht.le.trans hK) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) he).trans hy)
      (exp_pos _).le),hp⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma room_bounded (hL : 0 ≤ L) (hK : 0 ≤ K) : room D P K L ⊆ closedBall 0 K := by
  intro z hz
  have e := mem_closedBall_zero_iff.mp (ThinArray.box_ball hL hK hz)
  change ‖((z.1,z.2.1),z.2.2)‖ ≤ K at e
  rw [mem_closedBall_zero_iff]
  simpa only [Prod.norm_def,max_assoc] using e

end HaefligerThurston.Placement
