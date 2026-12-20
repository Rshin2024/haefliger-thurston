import PlaceJoint

/-!
# One simultaneous rapid motion for every address increment

Both maps and inverses have joint estimates in all fixed orders,
including derivatives in the time variable. The support in all
narrow directions stays in the prescribed outer scale.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Metric Real Filter
open Assembly.Rates (Dominates)
open ThinArray (Joint Covers)

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {L d : I → ℝ} {K h c : ℝ}

structure Journey (L d : I → ℝ) (K h : ℝ) (p : I → ℝ → Diff (Space D P)) : Prop where
  regular : Joint L p
  start : ∀ i, p i 0 = 1
  endRule : ∀ i, Carries K (L i) (d i) h (p i 1)
  support : ∀ i t, Fixes (room D P (|K|+5) (L i)) (p i t)

lemma scale_room {x : ℝ} {R : ℝ} :
    MapsTo (scaling D P (-x)) (closedBall 0 R) (room D P R x) := by
  intro z hz
  have he : regroup D P z ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖((z.1,z.2.1),z.2.2)‖ ≤ R
    simpa only [Prod.norm_def,max_assoc] using hz
  have e := ThinArray.shrink_maps x R he
  rw [ThinArray.stretch_inv] at e
  exact e

lemma powerScale_sq (s : ℝ) : (powerScale s)^2 = exp (-s) := by
  rw [sq,powerScale,← exp_add]
  congr 1
  ring

lemma final_size {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (he : m * (ε*c/2) = 4*h) :
    m * (ε * intensity c (powerScale x,1) / 2) = exp (-x)*h := by
  rw [intensity,clock_finish,mul_one,strength_at (abs_le.mpr (powerScale_range hx)),powerScale_sq]
  calc
    _ = exp (-x) * (m * (ε*c/2)) / 4 := by ring
    _ = _ := by rw [he]; ring

theorem positive_journey (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K : ℝ) (hh : 0 ≤ h) (hl : ∀ i, 0 ≤ L i) (hd : ∀ i, 0 ≤ d i)
    (ht : Tendsto L cofinite atTop) (hw : Dominates d L) :
    ∃ p : I → ℝ → Diff (Space D P), Journey L d K h p := by
  obtain ⟨m,c,hc,he⟩ := pulses_exist (show 0 ≤ 4*h by positivity)
  let p := fun i t => profile (D × P) K hc m (powerScale (d i),t)
  let e := fun i => scaling D P (-(L i))
  have hf : Joint L p := profile_joint hw hd ht K hc m
  have ha : Moderate L (fun i => ‖(e i).toContinuousLinearMap‖) :=
    scaling_cost (s:=fun i => -L i) (fun i => by rw [abs_neg,abs_of_nonneg (hl i)])
  have hb : Moderate L (fun i => ‖(e i).symm.toContinuousLinearMap‖) := by
    simp only [e,scaling_inverse,neg_neg]
    exact scaling_cost (fun i => (abs_of_nonneg (hl i)).le)
  refine ⟨fun i t => linearChange (e i) (p i t),joint_linear e hf hl ha hb,?_,?_,?_⟩
  · intro i
    have hp : p i 0 = 1 := profile_off K hc m (by simp [intensity,clock_start])
    rw [hp,map_one]
  · intro i
    apply carry_positive _ (hd i)
    intro u hu hv
    unfold p profile
    rw [pulse_power K _ m hu hv,final_size (hd i) he]
  · intro i t
    exact ThinArray.fixes_linear _ (Inside.fixes (u:=p i t) (profile_support _ _ _ _)) scale_room

theorem journey (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K h : ℝ) (hl : ∀ i, 0 ≤ L i) (hd : ∀ i, 0 ≤ d i)
    (ht : Tendsto L cofinite atTop) (hw : Dominates d L) :
    ∃ p : I → ℝ → Diff (Space D P), Journey L d K h p := by
  rcases le_total 0 h with e|e
  · exact positive_journey D P K e hl hd ht hw
  obtain ⟨p,hp⟩ := positive_journey D P K (neg_nonneg.mpr e) hl hd ht hw
  exact ⟨_,hp.regular.inv,fun i => by rw [hp.start,inv_one],
    fun i => (hp.endRule i).reverse,fun i t => (hp.support i t).inv⟩

variable {p : I → ℝ → Diff (Space D P)}

lemma Journey.isotopic (he : Journey L d K h p) (hl : ∀ i, 0 ≤ L i) (i : I) :
    Isotopic (p i 1) := by
  obtain ⟨G,_,hG⟩ := he.regular
  refine ⟨fun t => p i (smoothTransition t),|K|+5,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [smoothTransition.zero_of_nonpos ht,he.start]
  · intro t ht
    rw [smoothTransition.one_of_one_le ht]
  · intro t
    exact (ThinArray.fixes_le (he.support i _) (room_bounded (hl i) (by positivity))).inside
  · exact (hG i).smooth.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · exact (hG i).inv.smooth.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

lemma Journey.over {a : ThinArray.Weight I} {w : ThinArray.Witness a}
    (he : Journey w.val d K h p) (t : I → ℝ) :
    ThinArray.Over w (fun i => linearChange (regroup D P) (p i (t i))) :=
  ⟨regroup_both w.nonneg (he.regular.slice t),|K|+5,by positivity,
    fun i => ThinArray.fixes_linear _ (he.support i _) (fun _ hz => hz)⟩

end HaefligerThurston.Placement
