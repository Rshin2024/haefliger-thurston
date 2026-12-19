import FourierPassRead
/-!
# Both old-row actions satisfy their tests with the selected precision sequence
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

variable [DecidableEq ι] {S : TorusJets.Schedule b q} {d : Demand}

namespace Route
variable {u : Route S P}

lemma large : 1 ≤ u.ceiling := (u.low q).trans u.initial_height

theorem transition (h : u.Clock t) (hm : ∀ r, 1≤M r) (hr : u.ceiling≤r₀) (e : s<q) :
    Send ι t (base S q) u.ceiling r₀ M
      (u.mid t r₀ M s) (u.inputs t r₀ M s) (u.near t r₀ M (s+1)) (u.prep t r₀ M s) := by
  let a := u.part s
  have hu := Row.simple h.small
  have hp := h.budget s e
  have h₀ : 1 ≤ r₀ := large.trans hr
  have h₁ : middle S s (u.asks s) ≤ u.ceiling :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (u.tall e)
  have h₂ : a.height ≤ u.ceiling :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (u.tall e)
  have h₃ := (through S s)
  have h₄ := base_mono S e
  rw [base_next] at h₄
  have he := base_ge S s
  constructor
  · intro v hv b hb c hc y hy
    have hb' : base S s + 2 ≤ base S q := by unfold amp at h₃;omega
    have h₅ := (a.middlePrice (u.prices (s+1))).large h.pos hu hm
    have f := (hv b hb c hc).send h.pos h.small h₅ h₀ hy h₁ le_rfl
      hb' (by unfold amp;omega) (by omega) hp.mid
    rw [inputs,u.advance e,Part.prior,Price.push_val]
    exact f.1
  · intro v hv b hb c hc y hy
    obtain ⟨x,y⟩ := y
    have h₅ := (u.prices (s+1)).large h.pos hu hm
    rw [prep,inside,Price.push_val]
    have e₁ : order a.k (entry S s) ≤ u.ceiling := (le_max_left _ _).trans h₂
    have e₂ : order a.k a.error ≤ u.ceiling := (le_max_right _ _).trans h₂
    have e₃ : order a.k (entry S s) ≤ (u.asks (s+1)).low := by rw [u.next];exact a.higher
    have e₄ : order a.k a.error ≤ (u.asks (s+1)).low := by rw [u.next];exact a.enough
    have hq : a.error+2 ≤ (u.asks (s+1)).fine := by rw [u.next];exact a.edge
    exact (hv b hb c hc).send_pair h.pos h.small h₅ h₀ hy e₁ e₃ e₂ e₄
      (by omega) (by rw [base_next];omega) (entry_ge _ _) hq hp.single hp.pair

end Route

end HaefligerThurston.Fourier.Tower.Pass
