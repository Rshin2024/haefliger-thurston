import SlitUniformChoice

/-!
# Physical meaning of projection equality on a fixed support stage

The finite discard, the support witness, the radius and the collar
width apply to the entire simplex. Parameters need not be constant or
continuous as functions of the slot index.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Filter Set Real Metric AffinePlot

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {n : ℕ} {C : I → Set (E × E)}
  {p q : Choice I n → ambient a E} {f g : I → Point n → E → E}

def Represents (p : Choice I n → ambient a E) (f : I → Point n → E → E) :=
  ∀ t : Choice I n, Describes (p t) (fun i => f i (t i))

lemma Represents.uniform (h : Represents p f) (k : Represents p g) :
    ∀ᶠ i in cofinite, ∀ t, f i t = g i t := by
  have : Nonempty (Point n) := ⟨last n⟩
  apply all_parameters.mp
  intro t
  filter_upwards [h t,k t] with i hi hj
  exact funext fun z => (hi z).symm.trans (hj z)

lemma Represents.marked (hf : Represents p f) (hg : Represents q g) (U : Region a E)
    (locality : ∀ w v : Witness a, ∀ i, v.val i ≤ w.val i → ∀ R S : ℝ,
      0 ≤ R → R ≤ S → U.zone w R i ⊆ U.zone v S i) :
    (∀ t, (p t)⁻¹ * q t ∈ U.mark) ↔
      ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite,
        ∀ t, ∀ z ∉ U.zone w R i, f i t z = g i t z := by
  have : Nonempty (Point n) := ⟨last n⟩
  constructor
  · intro h
    let Q (i : I) (t : Point n) (s R : ℝ) :=
      ∀ w : Witness a, w.val i = s → ∀ z ∉ U.zone w R i, f i t z = g i t z
    have e := locality
    have hq : Uniform.Increasing Q := by
      intro i t u v R S hv hr hs he w hw z hz
      let w' : Witness a := ⟨fun j => max u (w.val j),fun j =>
        (w.nonneg j).trans (le_max_right ..),fun M hm =>
          (w.faster M hm).mono (fun _ h₀ => h₀.trans (le_max_right ..))⟩
      have eq : w'.val i = u := max_eq_left (hw.le.trans hv)
      exact he w' eq z (fun h₀ => hz (e w' w i (by rw [eq,hw];exact hv) R S hr hs h₀))
    have h₀ (t : Choice I n) : ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧
        ∀ᶠ i in cofinite, Q i (t i) (w.val i) R := by
      obtain ⟨w,R,hr,he⟩ := agree_iff.mp (h t)
      refine ⟨w,R,hr,?_⟩
      filter_upwards [he,hf t,hg t] with i hi hu hv
      intro v h₁ z hz
      rw [← hu,← hv]
      exact hi z (fun h₂ => hz (e w v i h₁.le R R hr le_rfl h₂))
    obtain ⟨w,R,hr,he⟩ := Uniform.common hq h₀
    exact ⟨w,R,hr,he.mono (fun i hi t => hi t w rfl)⟩
  rintro ⟨w,R,hr,he⟩ t
  apply agree_iff.mpr
  refine ⟨w,R,hr,?_⟩
  filter_upwards [he,hf t,hg t] with i hi hu hv
  intro z hz
  rw [hu,hv]
  exact hi _ _ hz


lemma Represents.shape (hf : Represents p f) (hg : Represents q g) (U : Shape I E) :
    (∀ t, (p t)⁻¹ * q t ∈ U.mark a) ↔
      ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite,
        ∀ t, ∀ z ∉ (U.solid a).zone w R i, f i t z = g i t z :=
  hf.marked hg _ (fun _ _ _ hi _ _ hr hs =>
    inter_subset_inter (closedBall_subset_closedBall hs) (U.data.grow hi hr hs))

lemma Represents.exterior (hf : Represents p f) (hg : Represents q g) (S : I → Set E) :
    (∀ t, (p t)⁻¹ * q t ∈ (exterior a S).mark) ↔
      ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite,
        ∀ t, ∀ z ∉ (exterior a S).zone w R i, f i t z = g i t z := by
  apply hf.marked hg
  intro u v i _ R T _ he z hz y hy
  exact (exp_le_exp.mpr (neg_le_neg he)).trans (hz y hy)

lemma Represents.paired (hf : Represents p f) (h : ∀ t, p t ∈ periodic a C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in cofinite, ∀ t, ∀ x v, (x,v) ∈ C i →
      ∀ z, dist z x < ε → f i t (z+v) = f i t z + v := by
  have : Nonempty (Point n) := ⟨last n⟩
  let Q (i : I) (t : Point n) (_ R : ℝ) := ∀ x v, (x,v) ∈ C i →
    ∀ z, dist z x < exp (-R) → f i t (z+v) = f i t z + v
  have grow : Uniform.Increasing Q := fun _ _ _ _ _ _ _ _ he k x v h z hz =>
    k x v h z (hz.trans_le (exp_le_exp.mpr (neg_le_neg he)))
  have he (t : Choice I n) : ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite,
      Q i (t i) (w.val i) R := by
    obtain ⟨ε,hε,hc⟩ := (raw_periodic _).mp (h t)
    obtain ⟨R,hr,hR⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hε)).exists
    refine ⟨a.initial,R,hr,?_⟩
    filter_upwards [hc,hf t] with i hi hj
    intro x v hx z hz
    rw [← hj,← hj]
    exact hi x v hx z (hz.trans_le hR)
  obtain ⟨w,R,hr,hR⟩ := Uniform.common grow he
  exact ⟨exp (-R),exp_pos _,hR⟩

lemma SmoothFamily.represents (h : SmoothFamily p) :
    ∃ (w : Witness a) (f : I → Point n → E → E), Represents p f ∧
      Extension w (fun i t z => f i t z - z) := by
  obtain ⟨w,d,hd,he⟩ := h
  refine ⟨w,fun i t z => z + d i t z,he,?_⟩
  simpa only [add_sub_cancel_left] using hd

end HaefligerThurston.ThinArray.Slit
