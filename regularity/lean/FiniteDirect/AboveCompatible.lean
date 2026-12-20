import FiniteDirect.Order
import FiniteDirect.AboveGerm

/-!
# Continuity of changes of transverse coordinates

For each fixed parameter x, the transition from one coordinate to
another at x is represented by a local diffeomorphism. The same
representative works near x by the common transport law.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open Nerve Filter
open scoped Topology ContDiff

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Tube (n : ℕ) (X : Type) := X → X → Coord n

def Diagonal (T : Tube n X) : Prop := ∀ x,
  Tendsto (fun p : X × Model n => T p.1 x p.2) (𝓝 (x,0)) (𝓝 0)

structure Compatible (T : Tube n X) (U : Set X) (f : X → Coord n) : Prop where
  localAt : ∀ x ∈ U, Local (f x)
  target : ∀ x ∈ U, ContinuousAt (fun p => f p 0) x
  linear : ∀ x ∈ U, ContinuousAt (fun p => fderiv ℝ (f p) 0) x
  carries : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f x ∘ T y x =ᶠ[𝓝 0] f y

variable {T : Tube n X} {U V : Set X} {f g : X → Coord n} {x : X}

def along (T : Tube n X) (p : Y → X) : Tube n Y := fun u v => T (p u) (p v)

omit [FiniteDirect.Regularity] in
lemma Diagonal.pull (h : Diagonal T) {p : Y → X} (hp : Continuous p) :
    Diagonal (along T p) := fun y =>
  (h (p y)).comp (((hp.comp continuous_fst).prodMk continuous_snd).tendsto (y,0))

lemma Compatible.pull (h : Compatible T U f) {p : Y → X} (hp : Continuous p) :
    Compatible (along T p) (p ⁻¹' U) (f ∘ p) where
  localAt _ hx := h.localAt _ hx
  target _ hx := (h.target _ hx).comp hp.continuousAt
  linear _ hx := (h.linear _ hx).comp hp.continuousAt
  carries y hx := (hp.tendsto y).eventually (h.carries _ hx)

lemma Compatible.tip_cont (h : Compatible T U f) (ho : IsOpen U) (hx : x ∈ U) :
    ContinuousAt (fun y => tip (f y)) x := by
  apply (h.target _ hx).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (h.localAt y hy).tip_eq

lemma Compatible.der_cont (h : Compatible T U f) (ho : IsOpen U) (hx : x ∈ U) :
    ContinuousAt (fun y => derivative (pin (f y))) x := by
  apply (Units.isOpenEmbedding_val (R := Model n →L[ℝ] Model n)).isEmbedding.continuousAt_iff.mpr
  apply (h.linear _ hx).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (h.localAt y hy).derivative_eq

lemma Compatible.ratio_cont (h : Compatible T U f) (j : Compatible T V g)
    (hd : Diagonal T) (hu : IsOpen U) (hv : IsOpen V) (hx : x ∈ U) (hy : x ∈ V) :
    ContinuousAt (fun y => ratio (f y) (g y)) x := by
  obtain ⟨c,hc,e⟩ := (h.localAt x hx).ratio_chart (j.localAt x hy)
  have eh : ∀ᶠ p : X × Model n in 𝓝 (x,0),
      c.map (f x (T p.1 x p.2)) = g x (T p.1 x p.2) := (hd x).eventually e
  rw [nhds_prod_eq] at eh
  apply continuousAt_of_sheet c
  · simp only [Function.comp_def,ratio_start]
    exact h.tip_cont hu hx
  filter_upwards [hu.mem_nhds hx,hv.mem_nhds hy,h.carries x hx,j.carries x hy,eh.curry,
    (h.target x hx).preimage_mem_nhds (c.map.open_source.mem_nhds hc)] with y a b hf hg he hy'
  have e₀ := (ratio_start (f y) (g y)).trans (h.localAt y a).tip_eq
  have hyc : f y 0 ∈ c.map.source := hy'
  refine ⟨e₀.symm ▸ hyc,?_⟩
  apply Eq.trans ((h.localAt y a).ratio_at (j.localAt y b) c hyc _)
  · exact germ_eq.mpr ⟨e₀.symm,EventuallyEq.rfl⟩
  filter_upwards [hf,hg,he] with z he₁ he₂ he₃
  exact (congrArg c.map he₁.symm).trans (he₃.trans he₂)

end FiniteOrderTools.FiniteGerms.Above
