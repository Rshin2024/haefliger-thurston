import PlacePhase
import ShiftDimension

/-!
# Exact conjugation for a uniform address increment

The pulse acts between the two linear scalings. This leaves just the
outer scaling in its derivative costs. A reverse increment is implemented
by the inverse of the corresponding positive motion.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Metric Real

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {L d h q q' K : ℝ} {g : Diff (Space D P)}

def Carries (K L d h : ℝ) (g : Diff (Space D P)) :=
  ∀ q q' : ℝ, 0 ≤ q → 0 ≤ q' → q' - q = h →
    ∀ z ∈ window D P K (1/2),
      g • chart D P K L d q z = chart D P K L d q' z

lemma Carries.reverse (e : Carries K L d (-h) g) : Carries K L d h g⁻¹ := by
  intro q q' hq hq' hu z hz
  rw [← e q' q hq' hq (by linarith) z hz,inv_smul_smul]

lemma carry_positive (L : ℝ) (hd : 0 ≤ d)
    (e : ∀ u : Space D P, |u.1| < 1 → ‖u.2‖ ≤ |K|+1 →
      g • u = (travel (exp (-d)*h) u.1,u.2)) :
    Carries K L d h (linearChange (scaling D P (-L)) g) := by
  intro q q' hq hq' hu z hz
  let u := scaling D P (-d) z
  have hw := scale_in_work hd (le_refl (1/2:ℝ)) hz
  have hx : |u.1| < 1 := (work_first hw).trans_lt (by norm_num)
  have hy : ‖u.2‖ ≤ |K|+1 := (work_second hw).trans (by linarith)
  have hs := mul_nonneg (exp_pos (-d)).le hq
  have ht := mul_nonneg (exp_pos (-d)).le hq'
  rw [chart_def,chart_def]
  change scaling D P (-L) (g • ((scaling D P (-L)).symm
    (scaling D P (-L) (mover (D × P) K (exp (-d)*q) • u)))) =
    scaling D P (-L) (mover (D × P) K (exp (-d)*q') • u)
  rw [ContinuousLinearEquiv.symm_apply_apply,mover_eq hs hx hy,mover_eq ht hx hy,
    e (travel (exp (-d)*q) u.1,u.2) (travel_near hx hs) hy]
  have hsum : exp (-d)*q + exp (-d)*h = exp (-d)*q' := by rw [← mul_add,show q+h=q' by linarith]
  rw [travel_add (abs_lt.mp hx).2 hs,hsum]

lemma isotopic_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Diff E} (h : Isotopic g) : Isotopic g⁻¹ := by
  obtain ⟨p,r,hp⟩ := h
  exact ⟨fun t => (p t)⁻¹,r,⟨fun t e => by rw [hp.start t e,inv_one],
    fun t e => by rw [hp.finish t e],fun t => (hp.inside t).inv,hp.inverse,
    by simpa only [inv_inv] using hp.forward⟩⟩

theorem single_positive (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K L : ℝ) (hd : 0 ≤ d) (hh : 0 ≤ h) :
    ∃ g : Diff (Space D P), Isotopic g ∧ Carries K L d h g := by
  obtain ⟨p,hp⟩ := mover_isotopy (K:=K) (E:=D × P) (mul_nonneg (exp_pos (-d)).le hh)
  exact ⟨_,⟨_,_,hp.linear (scaling D P (-L))⟩,carry_positive L hd
    (fun _ hx hy => mover_eq (mul_nonneg (exp_pos _).le hh) hx hy)⟩

theorem single_move (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K L h : ℝ) (hd : 0 ≤ d) :
    ∃ g : Diff (Space D P), Isotopic g ∧ Carries K L d h g := by
  rcases le_total 0 h with hn|hn
  · exact single_positive D P K L hd hn
  obtain ⟨g,hg,he⟩ := single_positive D P K L hd (neg_nonneg.mpr hn)
  exact ⟨_,isotopic_inverse hg,he.reverse⟩

end HaefligerThurston.Placement
