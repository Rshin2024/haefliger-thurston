import FourierGraphInverse
/-!
# The map on the inverse destination graph is a true periodic diffeomorphism
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open ThinArray.Slit.Analysis

lemma slice_bound {U : ambient n ι→Space ι} (h : ContDiff ℝ ∞ U)
    (a : Size U r c) (t : Param n) : Size (fun x => U (t,x)) r c := by
  let V := fun z : ambient n ι => U ((t,(0:Space ι))+z)
  have hs : ContDiff ℝ ∞ V := h.comp (contDiff_const.add contDiff_id)
  have hb : Size V r c := by
    intro z i hi
    unfold V;rw [iteratedFDeriv_comp_add_left]
    exact a _ i hi
  have he : (fun x => U (t,x)) = V ∘ ContinuousLinearMap.inr ℝ (Param n) (Space ι) := by
    funext x;change _ = U ((t,(0:Space ι))+((0:Param n),x));simp
  rw [he]
  exact Gauge.pre (ContinuousLinearMap.norm_inr_le_one ..) hs hb

lemma realization [Nonempty ι] (f : Point m→Space ι→Space ι)
    (h : Gauge.Extension d A (fun t => f t-id)) (hh : d*A 1≤1/2)
    (e : ∀ t (v : Deck ι) x, f t (v.val+x) = v.val + f t x) :
    ∃ z : Point m→Lifts ι, (∀ t, action (z t) = f t) ∧ Controlled d A z := by
  obtain ⟨U,hs,ha,hv⟩ := h
  have a (t : Point m) : ∃ g : Lifts ι, action g=f t := by
    have he : f t-id=(fun x => U (t.val,x)) := funext fun x => (hv _ _).symm
    have hu : ContDiff ℝ ∞ (f t-id) := by
      rw [he];exact hs.comp (contDiff_const.prodMk contDiff_id)
    have ht := hu.add contDiff_id
    have q : ContDiff ℝ ∞ ((f t-id)+id) := ht
    rw [sub_add_cancel] at q
    apply Gauge.lift q _ (e t)
    rw [he]
    exact (slice_bound hs (ha 1) _).mono le_rfl hh
  choose z hz using a
  exact ⟨z,hz,U,hs,ha,fun t x => by rw [hv];simp only [displacement,hz]⟩

def inverseCost (A B : ℕ→ℝ) := cost (fee A) B
def forwardCost (A B : ℕ→ℝ) := fee (inverseCost A B)

def result (p : Point n→Actual ι) (γ : Point m→Ω ι→Point n) :=
  fun t => eval (fun x => p (γ t x))

def backward (g : Point n→Lifts ι) (γ : Point m→Ω ι→Point n) :=
  fun t x => action (g (γ t (project x)))⁻¹ x

theorem inverse_field [Nonempty ι] (h : Controlled d A g) (w : Parametric B γ)
    (ha : ∀ r, 0≤A r) (hd : 0≤d) (hu : d≤1)
    (low : d*A 1≤1/2) (high : d*inverseCost A B 1≤1/2) :
    ∃ z : Point m→Lifts ι, (∀ t, action (z t) = backward g γ t) ∧ Controlled d (inverseCost A B) z := by
  have e := substitute (h.inverse ha hd hu low) w
  apply realization (backward g γ) e high
  intro t v x
  simp only [backward,project_deck]
  exact action_deck _ v x

end HaefligerThurston.Fourier.Graph
