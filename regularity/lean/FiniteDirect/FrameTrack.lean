import FiniteDirect.Order
import FiniteDirect.AboveThickRead
import FiniteDirect.FrameSheet
import FiniteDirect.BoxReading

/-!
# Local readings over a parameter sphere

Two spatial transports that preserve a single local coordinate have
the same germ by injectivity of the coordinate at the endpoint.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open scoped Topology ContDiff
open Hur.SphereGlue Filter Set Front
open FiniteTransport (Parameters)
open FiniteTransport.Box (unitRegion)

variable {n m k : ℕ} {d : FramedCover n m (Edge k)} {h : Thick d}
    {i j : IX m} {x : Edge k} {z : Model n}


abbrev Joint (k n : ℕ) := Edge k × Model n
abbrev Triple (k n : ℕ) := Edge k × Edge k × Model n
abbrev ArrowFn (k n : ℕ) := Triple k n → Model n
abbrev View (k n : ℕ) := Coord k × Model n → Model n

def First (h : Thick d) (i : IX m) (x : Edge k) (z : Model n) (T : ArrowFn k n) : Prop :=
  ∀ᶠ p : Triple k n in 𝓝 (x,x,z), h.fn i p.2.1 (T p) = h.fn i p.1 p.2.2

structure Carries (h : Thick d) (x : Edge k) (z : Model n) (T : ArrowFn k n) : Prop where
  tends : Tendsto T (𝓝 (x,x,z)) (𝓝 z)
  all : ∀ i, x ∈ d.U i → First h i x z T

namespace Thick
variable (h : Thick d)
lemma view_inverse (hi : x ∈ d.U i) (hz : z ∈ (unitRegion n).K) :
    ∃ f g : View k n, PairAt f g (loc x) z ∧
      ∀ᶠ p : Joint k n in 𝓝 (x,z), f (loc p.1,p.2) = h.fn i p.1 p.2 := by
  obtain ⟨f,hs,he⟩ := h.smooth i x hi z hz
  have h₀ : (fun y => f (loc x,y)) =ᶠ[𝓝 z] h.fn i x :=
    ((continuous_const.prodMk continuous_id).tendsto z).eventually he
  have hi' : IsUnit (fderiv ℝ (fun y => f (loc x,y)) z) :=
    (h₀.fderiv_eq (𝕜:=ℝ)).symm ▸ h.invertible i x hi z hz
  obtain ⟨g,hg⟩ := inverse_at hs hi'
  exact ⟨f,g,hg,he⟩

variable {T U : ArrowFn k n}
lemma transport_other (hi : x ∈ d.U i) (hz : z ∈ (unitRegion n).K)
    (ht : Tendsto T (𝓝 (x,x,z)) (𝓝 z)) (hr : First h i x z T) : Carries h x z T := by
  refine ⟨ht,fun j hj => ?_⟩
  obtain ⟨g,_,_,_,he⟩ := h.overlap i j x hi hj z hz
  have h₀ : Tendsto (fun p : Triple k n => (p.1,p.2.2)) (𝓝 (x,x,z)) (𝓝 (x,z)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have h₁ : Tendsto (fun p : Triple k n => (p.2.1,T p)) (𝓝 (x,x,z)) (𝓝 (x,z)) :=
    (continuous_snd.fst.tendsto _).prodMk_nhds ht
  filter_upwards [hr,h₀.eventually he,h₁.eventually he] with p hp hq hu
  exact hu.symm.trans ((congrArg g.map hp).trans hq)

def formula (f g : View k n) (p : Triple k n) : Model n :=
  g (loc p.2.1,f (loc p.1,p.2.2))

lemma forced {f g : View k n} (hi : x ∈ d.U i) (hg : PairAt f g (loc x) z)
    (he : ∀ᶠ p : Joint k n in 𝓝 (x,z), f (loc p.1,p.2) = h.fn i p.1 p.2)
    (ht : Carries h x z T) :
    T =ᶠ[𝓝 (x,x,z)] formula f g := by
  have h₀ : Tendsto (fun p : Triple k n => (p.1,p.2.2)) (𝓝 (x,x,z)) (𝓝 (x,z)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have h₁ : Tendsto (fun p : Triple k n => (p.2.1,T p)) (𝓝 (x,x,z)) (𝓝 (x,z)) :=
    (continuous_snd.fst.tendsto _).prodMk_nhds ht.tends
  have h₂ : Tendsto (fun p : Triple k n => (loc p.2.1,T p)) (𝓝 (x,x,z)) (𝓝 (loc x,z)) :=
    ((loc_cont _).comp continuous_snd.fst).tendsto _ |>.prodMk_nhds ht.tends
  filter_upwards [ht.all i hi,h₀.eventually he,h₁.eventually he,h₂.eventually hg.left]
    with p hp hq hu hl
  exact hl.symm.trans (congrArg (fun y => g (loc p.2.1,y))
    (hu.trans (hp.trans hq.symm)))

lemma unique (hz : z ∈ (unitRegion n).K) (ht : Carries h x z T) (hu : Carries h x z U) :
    T =ᶠ[𝓝 (x,x,z)] U := by
  obtain ⟨i,hi⟩ := d.exists_active x
  have hw := d.active x i hi
  obtain ⟨_,_,hg,he⟩ := h.view_inverse hw hz
  exact (h.forced hw hg he ht).trans (h.forced hw hg he hu).symm

end Thick

end FiniteOrderTools.FiniteGerms.Above
