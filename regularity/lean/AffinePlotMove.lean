import AffinePlotMotion
import AffinePlotFinite
import RapidLayout

/-!
# Compression of a smooth plot cycle into a prescribed open set

The signed ordered prism for left multiplication gives a homotopy
to conjugation, in every degree. A compactly supported isotopy whose
endpoint is a homothety on a large ball moves all plots at once.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Set Metric Finsupp Prism Refinement.Tuples

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n k : ℕ}
  {g : Diff E} {p : ℝ → Diff E} {r : ℝ} (h : Shifts.Isotopy g p r)

def drawTrack (h : Shifts.Isotopy g p r) (σ : Plot E n) (k : ℕ) :
    Raw (Mark n) →+ Chain E k :=
  render (fun v => atom (track h σ v))

lemma drawTrack_boundary (σ : Plot E n) (k : ℕ) (z : Raw (Mark n)) :
    differential k (drawTrack h σ (k+1) z) = drawTrack h σ k (boundary _ z) := by
  apply render_boundary (fun v => atom (track h σ v)) (fun v => atom (track h σ v))
    (differential k).toAddMonoidHom _ z
  intro v
  simp only [LinearMap.toAddMonoidHom_coe,differential_atom,track_face]

lemma drawTrack_side (σ : Plot E (n+1)) (i : Fin (n+2)) (k : ℕ) (z : Raw (Mark n)) :
    drawTrack h σ k (reindex (liftFace i) z) = drawTrack h (σ.face i) k z := by
  rw [drawTrack,drawTrack,render_map]
  simp only [track_side]

def isotopyTrace (h : Shifts.Isotopy g p r) (n : ℕ) : Chain E n →ₗ[ℤ] Chain E (n+1) :=
  linearCombination ℤ (fun σ => drawTrack h σ (n+1) (slab n))

lemma isotopyTrace_atom (σ : Plot E n) :
    isotopyTrace h n (atom σ) = drawTrack h σ (n+1) (slab n) := by
  rw [isotopyTrace,atom,linearCombination_single,one_smul]

lemma drawTrack_high (σ : Plot E n) :
    drawTrack h σ n (word (List.ofFn high)) = push g n (atom σ) := by
  rw [drawTrack,render_vector,track_high,push_atom]

lemma drawTrack_low (σ : Plot E n) :
    drawTrack h σ n (word (List.ofFn low)) = atom σ := by
  rw [drawTrack,render_vector,track_low]

lemma isotopyTrace_boundary_atom (σ : Plot E (n+1)) :
    differential (n+1) (isotopyTrace h (n+1) (atom σ)) + isotopyTrace h n (differential n (atom σ)) =
      push g (n+1) (atom σ) - atom σ := by
  have e := congrArg (drawTrack h σ (n+1)) (slab_boundary n)
  rw [map_add,map_sub,drawTrack_high,drawTrack_low] at e
  rw [isotopyTrace_atom,drawTrack_boundary,← e,add_right_inj,differential_atom]
  simp only [map_sum,map_zsmul,drawTrack_side,isotopyTrace_atom]

theorem isotopyTrace_boundary (v : Chain E (n+1)) :
    differential (n+1) (isotopyTrace h (n+1) v) + isotopyTrace h n (differential n v) =
      push g (n+1) v - v := by
  have e := on_support ((differential (n+1)).comp (isotopyTrace h (n+1)) +
    (isotopyTrace h n).comp (differential n)) (push g (n+1) - LinearMap.id) v
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at e
  exact e (fun σ _ => isotopyTrace_boundary_atom h σ)

def InRegion (V : Set E) (σ : Plot E n) := ∀ t, Fixes V (σ.val t)

lemma transport_region {V : Set E} {b : ℕ} (hg : MapsTo (act g) (closedBall 0 (b:ℝ)) V)
    {σ : Plot E n} (hb : Bounded b σ) : InRegion V (transport g σ) := by
  intro t
  rw [transport_apply]
  have hi : Fixes (act g '' closedBall (0:E) b) (g * σ.val t * g⁻¹) :=
    (Inside.fixes (u:=σ.val t) (hb t)).image
  exact fun x hx => hi x (fun h => hx (hg.image_subset h))

lemma push_region {V : Set E} {b : ℕ} (hg : MapsTo (act g) (closedBall 0 (b:ℝ)) V)
    {v : Chain E n} (hb : ∀ σ ∈ v.support, Bounded b σ) :
    ∀ σ ∈ (push g n v).support, InRegion V σ := by
  have e : push g n v ∈ supported ℤ ℤ (InRegion V : Plot E n → Prop) := by
    apply supported_linear
    intro σ hσ
    change push g n (atom σ) ∈ _
    rw [push_atom]
    exact single_mem_supported ℤ 1 (transport_region hg (hb _ hσ))
  exact fun _ hσ => e hσ

variable [FiniteDimensional ℝ E]

/-- A single center and scale work for the support of the entire input cycle. -/
theorem compress_cycle (v : Chain E (n+1)) (hv : differential n v = 0)
    {V : Set E} (ho : IsOpen V) {c : E} (hc : c ∈ V) :
    ∃ (b : ℕ) (J : Diff E) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
      (∀ σ ∈ v.support, Bounded b σ) ∧
      (∀ x ∈ closedBall (0:E) b, J • x = c + θ • (x-c)) ∧
      (∀ σ ∈ (push J (n+1) v).support, InRegion V σ) ∧
      differential n (push J (n+1) v) = 0 ∧
      ∃ t : Chain E (n+2), differential (n+1) t = push J (n+1) v - v := by
  obtain ⟨b,hb⟩ := chain_support v
  obtain ⟨J,p,θ,hi,h₀,h₁,hj,ha⟩ := Shifts.compress_affine b c (ho.mem_nhds hc)
  have incl : closedBall (0:E) b ⊆ closedBall (0:E) (b+1) :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨b,J,θ,h₀,h₁,hb,fun x hx => ha x (incl hx),push_region (hj.mono_left incl) hb,
    by rw [push_boundary,hv,map_zero],isotopyTrace hi _ v,?_⟩
  have H := isotopyTrace_boundary hi v
  rwa [hv,map_zero,add_zero] at H

end HaefligerThurston.AffinePlot.Stairs
