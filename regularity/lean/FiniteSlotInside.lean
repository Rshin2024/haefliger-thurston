import FiniteSlotGap

/-!
# The inside field of a plot with a gap is an ordinary compact plot
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Metric Topology Filter
open AffinePlot (Point Param domain last bary)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {K U V : Set E} {x y : Plot E n} {z : E}

open scoped Classical in
def trim {E : Type} (U : Set E) (f : E → E) (z : E) := if z ∈ U then f z else z

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma trim_in (f : E → E) (hz : z ∈ U) : trim U f z = f z := by
  classical
  rw [trim,ite_eq_left hz]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma trim_out (f : E → E) (hz : z ∉ U) : trim U f z = z := by
  classical
  rw [trim,ite_eq_right hz]

lemma trim_formula {χ : E → ℝ} {f : E → E}
    (h₁ : ∀ z ∈ K, χ z = 1) (h₀ : ∀ z ∉ U, χ z = 0)
    (hq : ∀ z ∈ U, z ∉ K → f z = z) (z : E) :
    trim U f z = z + χ z • (f z - z) := by
  by_cases he : z ∈ U
  · rw [trim_in f he]
    by_cases hk : z ∈ K
    · rw [h₁ z hk,one_smul,add_sub_cancel]
    rw [hq _ he hk,sub_self,smul_zero,add_zero]
  rw [trim_out _ he,h₀ _ he,zero_smul,add_zero]

def Gap.restrict (h : Gap U x) (hu : IsOpen U) (t : Point n) : Equiv.Perm E where
  toFun := trim U (x.val t)
  invFun := trim U (x.val t).symm
  left_inv z := by
    by_cases he : z ∈ U
    · rw [trim_in _ he,trim_in _ (h.stays hu he t),Equiv.symm_apply_apply]
    rw [trim_out _ he,trim_out _ he]
  right_inv z := by
    by_cases he : z ∈ U
    · rw [trim_in _ he,trim_in _ (h.inverse hu he t),Equiv.apply_symm_apply]
    rw [trim_out _ he,trim_out _ he]

lemma Quiet.trim (h : Quiet K U x) (t : Point n) (hz : z ∉ K) :
    FiniteSlot.trim U (x.val t) z = z := by
  by_cases he : z ∈ U
  · rw [trim_in _ he,h _ _ he hz]
  exact trim_out _ he

variable [FiniteDimensional ℝ E]

theorem Gap.compact (h : Gap U x) (hu : IsOpen U) :
    ∃ y : AffinePlot.Plot E n, ∀ t, (y.val t).val = h.restrict hu t := by
  obtain ⟨K,hk,e,hq⟩ := h
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:E)
  obtain ⟨χ,dχ,_,h₁,hs⟩ := cutoff hk.isClosed
    (hu.inter (isOpen_ball (x:=(0:E)) (ε:=R+1)))
    (subset_inter e (hR.trans (closedBall_subset_ball (by linarith))))
  have h₀ (z) (hz : z ∉ U) := hs z (fun k => hz k.1)
  have he : Gap U x := ⟨K,hk,e,hq⟩
  have d (t : Point n) : ContDiff ℝ ∞ (trim U (x.val t)) := by
    rw [show trim U (x.val t) = _ from funext (trim_formula h₁ h₀ (hq t))]
    exact contDiff_id.add (dχ.smul ((x.valid.smooth t).sub contDiff_id))
  have di (t : Point n) : ContDiff ℝ ∞ (trim U (x.val t).symm) := by
    have q (z) (hz : z ∈ U) (ez : z ∉ K) : (x.val t).symm z = z :=
      (x.val t).symm_apply_eq.mpr (hq t z hz ez).symm
    rw [show trim U (x.val t).symm = _ from funext (trim_formula h₁ h₀ q)]
    exact contDiff_id.add (dχ.smul ((x.valid.inv.smooth t).sub contDiff_id))
  let f : Point n → Diff E := fun t =>
    ⟨he.restrict hu t,d t,di t,R,fun z hz => hq.trim t
      (fun hm => hz.not_ge (mem_closedBall_zero_iff.mp (hR hm)))⟩
  have hb : f (last n) = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    change trim U (x.val _) z = z
    rw [x.based]
    by_cases hz : z ∈ U
    · exact trim_in _ hz
    exact trim_out _ hz
  obtain ⟨F,hF,hv⟩ := x.valid
  let G := fun (p : Param n) (z : E) => z + χ z • (F p z - z)
  have dg : ContDiff ℝ ∞ (Function.uncurry G) :=
    contDiff_snd.add ((dχ.comp contDiff_snd).smul (hF.smooth.sub contDiff_snd))
  have eg (p : Param n) (z : E) (hz : R+1 < ‖z‖) : G p z = z := by
    have eh : χ z = 0 := hs z (fun h => hz.not_ge (mem_ball_zero_iff.mp h.2).le)
    simp only [G,eh,zero_smul,add_zero]
  have hg (t : Point n) (z : E) : f t • z = G t.val z := by
    change trim U (x.val t) z = z + χ z • (F t.val z - z)
    rw [hv]
    exact trim_formula h₁ h₀ (hq t) z
  exact ⟨⟨f,admit_function dg eg hg,hb⟩,fun _ => rfl⟩

end HaefligerThurston.FiniteSlot
