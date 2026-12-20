import FourierGraphWindow
/-!
# Exactly the actor displacement is spent on each collar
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

open Diagram.Bary Diagram.Grid
open scoped Classical
variable {a : List (Knob ι)} {v : Fin (m+1) → Positions ι n}

def Close (g : Actual ι) (ε : ℝ) :=
  ∃ h : Lifts ι, (torus ι).ρ h=g ∧ torusGauge h 1 ≤ ε

lemma move_collar {g : Actual ι} (h : Close g ε) {i : ι} {r c : ℝ}
    {x : Ω ι} (hx : x∈collarAt i c r) :
    (g⁻¹).val x∈collarAt i c (r+ε) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨y,rfl⟩ := (project_quotient ι).surjective x
  obtain ⟨t,ht,hr⟩ := hx
  let v := action f⁻¹ y - y
  have e : ‖v‖ ≤ ε := by
    change ‖displacement f⁻¹ y‖ ≤ _
    rw [Tower.inverse_value,norm_neg]
    exact ((Tame.size f 1 _).value).trans hf
  have hv : |v i|≤ε := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans e
  rw [←map_inv]
  change descend f⁻¹ (project y) ∈ _
  rw [descend_project]
  refine ⟨t+v i,?_,?_⟩
  · change ((t+v i:ℝ):UnitAddCircle) = ((action f⁻¹ y i:ℝ):UnitAddCircle)
    change ((t:ℝ):UnitAddCircle) = ((y i:ℝ):UnitAddCircle) at ht
    rw [AddCircle.coe_add,ht,←AddCircle.coe_add]
    exact congrArg circle (show y i+v i = action f⁻¹ y i by
      rw [show v i = action f⁻¹ y i-y i from rfl];abel)
  · rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add hr hv)

theorem Same.collar {i : ι} {r : ℝ} {C : Set ℝ}
    {p q : X→Actual ι} (a : X→Actual ι)
    (h : Same (⋃ c∈C, collarAt i c (r+ε)) p q) (e : ∀ t, Close (a t) ε) :
    Same (⋃ c∈C, collarAt i c r) (fun t => a t*p t) (fun t => a t*q t) := by
  apply h.action
  intro x hx t
  obtain ⟨c,hc,w⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨c,hc,move_collar (e t) w⟩

lemma close_sample {F : Gauge.Plots ι X} {u : Fin (n+1)→X} {R : Gauge.Rates}
    {L : Set (Space ι)} (e : Gauge.Realizes F u L R d g) {H : Model ι X}
    (h : (inclusion (act ι)).send H=F) (t : Point n) :
    Close (sample H u t) (1/8) := by
  refine ⟨g t,?_,e.small _⟩
  apply injective
  rw [tracks_value e.tracks,←h];rfl

end HaefligerThurston.Fourier.Graph
