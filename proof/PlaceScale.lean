import PlaceControl
import ThinArrayScaling

/-!
# Physical coordinate scales in the simultaneous construction

Coordinates have order (first narrow, remaining narrow, passive).
Both linear scalings act in all the narrow directions. The compact
mover between them acts only in the first coordinate.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Metric Real Set

variable {I D P E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  {w s : I → ℝ}

abbrev Space (D P : Type) := ℝ × D × P

def regroup (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Space D P ≃L[ℝ] (ℝ × D) × P :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ D P).symm

lemma vary_decay (e : I → E ≃L[ℝ] F) (hw : ∀ i, 0 ≤ w i) {u : I → Diff E} (h : Decays w u)
    (a : Moderate w (fun i => ‖(e i).toContinuousLinearMap‖))
    (b : Moderate w (fun i => ‖(e i).symm.toContinuousLinearMap‖)) :
    Decays w (fun i => linearChange (e i) (u i)) := by
  apply gauge_sub.mpr
  intro n
  exact ((a.mul ((b.add_one hw).pow n)).cost (gauge_sub.mp h n)
    (fun _ => gauge_nn _ _)).smaller (fun _ => linear_gauge _ _ _)

lemma vary_both (e : I → E ≃L[ℝ] F) (hw : ∀ i, 0 ≤ w i) {u : I → Diff E} (h : Both w u)
    (a : Moderate w (fun i => ‖(e i).toContinuousLinearMap‖))
    (b : Moderate w (fun i => ‖(e i).symm.toContinuousLinearMap‖)) :
    Both w (fun i => linearChange (e i) (u i)) := by
  have he : (fun i => linearChange (e i) (u i))⁻¹ = fun i => linearChange (e i) (u⁻¹ i) := by
    funext i
    rw [Pi.inv_apply,Pi.inv_apply,map_inv]
  exact ⟨vary_decay e hw h.1 a b,he.symm ▸ vary_decay e hw h.2 a b⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def scaling (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (t : ℝ) : Space D P ≃L[ℝ] Space D P :=
  ((regroup D P).trans (ThinArray.stretch (ℝ × D) P t)).trans (regroup D P).symm

lemma scaling_apply (t : ℝ) (z : Space D P) :
    scaling D P t z = (exp t * z.1,exp t • z.2.1,z.2.2) := rfl

lemma scaling_inverse (t : ℝ) : (scaling D P t).symm = scaling D P (-t) := by
  apply ContinuousLinearEquiv.ext
  funext z
  rw [scaling_apply,exp_neg]
  rfl

lemma scaling_norm (t : ℝ) :
    ‖(scaling D P t).toContinuousLinearMap‖ ≤ exp |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro z
  have e := (ThinArray.stretch (ℝ × D) P t).toContinuousLinearMap.le_opNorm (regroup D P z)
  have h := e.trans (mul_le_mul_of_nonneg_right (ThinArray.stretch_norm t) (norm_nonneg _))
  have hr (x : Space D P) : ‖regroup D P x‖ = ‖x‖ := by
    change ‖((x.1,x.2.1),x.2.2)‖ = _
    simp only [Prod.norm_def,max_assoc]
  rw [hr] at h
  change ‖scaling D P t z‖ ≤ _
  rw [← hr (scaling D P t z)]
  exact h

lemma scaling_cost (ht : ∀ i, |s i| ≤ w i) :
    Moderate w (fun i => ‖(scaling D P (s i)).toContinuousLinearMap‖) := by
  refine ⟨fun _ => norm_nonneg _,1,1,zero_le_one,zero_le_one,?_⟩
  intro i
  rw [one_mul,one_mul]
  exact (scaling_norm _).trans (exp_le_exp.mpr (ht i))

lemma scaling_both (ht : ∀ i, |s i| ≤ w i) {u : I → Diff (Space D P)} (h : Both w u) :
    Both w (fun i => linearChange (scaling D P (s i)) (u i)) := by
  apply vary_both _ (fun i => (abs_nonneg _).trans (ht i)) h (scaling_cost ht)
  simp only [scaling_inverse]
  exact scaling_cost (s:=fun i => -s i) (fun i => by rw [abs_neg]; exact ht i)

lemma regroup_both (hw : ∀ i, 0 ≤ w i) {u : I → Diff (Space D P)} (h : Both w u) :
    Both w (fun i => linearChange (regroup D P) (u i)) :=
  vary_both _ hw h (Moderate.const _ (norm_nonneg _)) (Moderate.const _ (norm_nonneg _))

end HaefligerThurston.Placement
