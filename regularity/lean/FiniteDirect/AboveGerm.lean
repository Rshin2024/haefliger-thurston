import FiniteDirect.Order
import FiniteDirect.GermStringsLink
import FiniteDirect.FrameInverse

/-!
# Recentring the germ of a local transverse coordinate

An individual germ at a fixed source need not vary continuously. The
ratio of two such germs is the arrow that will vary continuously.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open Nerve Filter
open scoped Topology ContDiff Classical
variable {n : ℕ}

abbrev Coord (n : ℕ) := Model n → Model n
abbrev FrameGroup (n : ℕ) := FiniteGerms.GL (Model n)

def Local (f : Coord n) : Prop :=
  ∃ g : Chart (Model n), 0 ∈ g.map.source ∧ g.map =ᶠ[𝓝 0] f

variable {f h : Coord n}

lemma local_of_unit (hs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ FiniteDirect.order f y)
    (hu : IsUnit (fderiv ℝ f 0)) : Local f := by
  obtain ⟨g,hg,e⟩ := Front.chart_of_unit hs hu
  exact ⟨g,hg,EventuallyEq.of_eq e⟩

def pin (f : Coord n) : Arrow (Model n) :=
  if h : Local f then germ h.choose 0 h.choose_spec.1 else unit 0

lemma pin_start (f : Coord n) : src (pin f) = 0 := by unfold pin; split <;> rfl

def tip (f : Coord n) : Model n := tgt (pin f)

def leg (f : Coord n) : Link (0 : Model n) (tip f) := ⟨pin f,pin_start f,rfl⟩

def ratio (f h : Coord n) := ((leg f).ratio (leg h)).val

lemma ratio_start (f h : Coord n) : src (ratio f h) = tip f :=
  ((leg f).ratio (leg h)).start

lemma Local.pin_eq (hf : Local f) :
    pin f = germ hf.choose 0 hf.choose_spec.1 := by rw [pin,dite_eq_left hf]

lemma pin_congr (e : f =ᶠ[𝓝 0] h) : pin f = pin h := by
  by_cases h₁ : Local f
  · have h₂ : Local h := ⟨h₁.choose,h₁.choose_spec.1,h₁.choose_spec.2.trans e⟩
    rw [h₁.pin_eq,h₂.pin_eq]
    exact germ_eq.mpr ⟨rfl,(h₁.choose_spec.2.trans e).trans h₂.choose_spec.2.symm⟩
  have h₂ : ¬ Local h := fun g => h₁ ⟨g.choose,g.choose_spec.1,g.choose_spec.2.trans e.symm⟩
  rw [pin,pin,dite_eq_right h₁,dite_eq_right h₂]

lemma Local.tip_eq (hf : Local f) : tip f = f 0 := by
  rw [tip,hf.pin_eq]
  exact hf.choose_spec.2.eq_of_nhds

lemma Local.derivative_eq (hf : Local f) : (derivative (pin f)).val = fderiv ℝ f 0 := by
  rw [hf.pin_eq]
  exact hf.choose_spec.2.fderiv_eq

lemma Local.continuous (hf : Local f) : ContinuousAt f 0 :=
  (hf.choose.map.continuousAt hf.choose_spec.1).congr_of_eventuallyEq hf.choose_spec.2.symm

lemma pin_product (f h : Coord n) : RepresentsProduct (pin f) (ratio f h) (pin h) := by
  have e : (leg f).follow ((leg f).ratio (leg h)) = leg h := by
    rw [Link.ratio,← Link.assoc,Link.follow_rev,Link.stay_follow]
  have h₀ := (leg f).witness ((leg f).ratio (leg h))
  rw [e] at h₀
  exact h₀

lemma ratio_unique {b : Arrow (Model n)} (e : RepresentsProduct (pin f) b (pin h)) :
    ratio f h = b := by
  have hs : tgt (pin f) = src b := by
    obtain ⟨_,_,_,_,_,a,c,_⟩ := e
    rw [a,c]
    rfl
  have ht : tgt b = tgt (pin h) := by
    obtain ⟨_,_,_,_,_,_,c,d⟩ := e
    rw [c,d]
    rfl
  let u : Link (tip f) (tip h) := ⟨b,hs.symm,ht⟩
  have he : (leg f).follow u = leg h := Link.ext (unique_product ((leg f).witness u) e)
  exact congrArg Link.val (show (leg f).ratio (leg h) = u by rw [← he,Link.ratio_follow])

lemma Local.ratio_at (hf : Local f) (hh : Local h) (g : Chart (Model n))
    (hg : f 0 ∈ g.map.source) (e : (g.map ∘ f) =ᶠ[𝓝 0] h) :
    ratio f h = germ g (f 0) hg := by
  have he := hf.choose_spec.2.eq_of_nhds
  have hv : hf.choose.map 0 ∈ g.map.source := he.symm ▸ hg
  apply ratio_unique
  refine ⟨hf.choose,g,0,hf.choose_spec.1,hv,hf.pin_eq,
    germ_eq.mpr ⟨he.symm,EventuallyEq.rfl⟩,?_⟩
  rw [hh.pin_eq]
  apply germ_eq.mpr
  exact ⟨rfl,(hh.choose_spec.2.trans e.symm).trans (hf.choose_spec.2.symm.fun_comp g.map)⟩

lemma Local.ratio_chart (hf : Local f) (hh : Local h) :
    ∃ g : Chart (Model n), f 0 ∈ g.map.source ∧ (g.map ∘ f) =ᶠ[𝓝 0] h := by
  let a := hf.choose
  let b := hh.choose
  let g := a.inverse.thenMap b
  have ha : 0 ∈ a.map.source := hf.choose_spec.1
  have hb : 0 ∈ b.map.source := hh.choose_spec.1
  have e : f 0 = a.map 0 := hf.choose_spec.2.eq_of_nhds.symm
  have hu : f 0 ∈ g.map.source := by
    rw [e]
    refine ⟨a.map.map_source ha,?_⟩
    change a.map.symm (a.map 0) ∈ b.map.source
    rwa [a.map.left_inv ha]
  refine ⟨g,hu,?_⟩
  filter_upwards [a.map.open_source.mem_nhds ha,hf.choose_spec.2,hh.choose_spec.2]
    with u h₁ h₂ h₃
  change b.map (a.map.symm (f u)) = h u
  change a.map u = f u at h₂
  rw [← h₂,a.map.left_inv h₁]
  exact h₃

lemma ratio_derivative (f h : Coord n) :
    derivative (ratio f h) * derivative (pin f) = derivative (pin h) :=
  Units.ext (product_linear (pin_product f h)).symm

end FiniteOrderTools.FiniteGerms.Above
