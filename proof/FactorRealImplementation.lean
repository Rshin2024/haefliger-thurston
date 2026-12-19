import FactorRealDependence
import FactorRealRapid

/-!
# Constructing the implementation from the low-frequency word

There are no transport or composition hypotheses on the supplied
low-frequency substitute. All geometry and all estimates for the
correction come from the preceding construction.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

/-- The properties still needed of the low-frequency word R and residual
G, before taking the fixed point. No dependence on the target is used. -/
structure Substitute (σ : Scale) (β : ℝ) (K L : ℕ → ℝ) where
  first : List (Disk (Space I))
  raw : Jet I → List (Disk (Space I) × Disk (Space I))
  g : Jet I → Space I → Space I
  smooth : ∀ v, ContDiff ℝ ∞ (g v)
  support : ∀ v x, 1+σ.δ/8 < ‖x‖ → g v x = 0
  blank : ∀ v, β < q μ σ.s 0 v → g v = 0
  residual : Residual μ σ β K g
  eval : ∀ p, ContinuousOn (fun v => g v p) {v | q μ σ.s 0 v ≤ β}
  equation : ∀ h, q μ σ.s 0 h ≤ β → ∀ x, x + field h x = word (raw h) • (x + g h x)
  fixed : ∀ h, q μ σ.s 0 h ≤ β → (raw h).map Prod.fst = first
  left : ∀ i, ∀ A ∈ first, N μ σ.s i A ≤ L i * σ.δ^7
  right : ∀ i h, q μ σ.s 0 h ≤ β → ∀ t ∈ raw h, N μ σ.s i t.2 ≤ L i * q μ σ.s i h / σ.δ^7

namespace Ready
variable {μ} {a : Atlas (Space I)} {σ : Scale} {β : ℝ} {K L : ℕ → ℝ}
  {z : Model μ a} (h : Ready z σ β K L)
  (w : Substitute μ σ β K L)
  {η ε : Jet I → ℝ} (b : ∀ v, Data a σ.δ (η v) (ε v) (w.g v))
  (he : ∀ v, ε v ≤ σ.δ^2)
  (Y : Disk (Space I)) (hy : Y ∈ targets I)
  (hY : z.est.W * total μ (2*bottom I) (displacement Y) ≤ σ.δ^2)

def bounds : Bounds σ (q μ σ.s) (step b (displacement_smooth Y) hy) :=
  z.est.bounds h.dimension h.order h.leading h.k h.cap_est w.residual b
    (fun v _ => he v) (displacement_smooth Y) hy hY

def implementation (A : Fin a.m → Disk (Space I)) (ha : ∀ v, (b v).Fits A)
    (hA : ∀ i j, N μ σ.s i (A j) ≤ L i * σ.δ ∧ N μ σ.s i (A j)⁻¹ ≤ L i * σ.δ) :
    Implementation (h.bounds w b he Y hy hY) Y (N μ σ.s) where
  rep v := rep (field v)
  raw := w.raw
  patches v := (b v).patches A
  first := w.first
  affine := List.ofFn A
  L := L
  L1 := h.l_one
  N1 := N_one μ σ.s
  split v hv := (b v).split_rep A (w.equation v hv)
  iterate v _ := (b v).iterate_rep (ha v) Y
  prescribed v hv := ⟨w.fixed v hv,(b v).patches_first A⟩
  raw_left := w.left
  affine_left i V hV := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hV
    exact hA i j
  raw_right := w.right
  tame i v hv := z.suf.tame h.order h.k_one h.cap_suf w.residual i v hv
    (b v) (ha v) (h.suffix i)

include h in
omit [μ.IsAddHaarMeasure] in
lemma dimension_le : Module.finrank ℝ (Space I) + 2 ≤ 2*σ.s := by
  have h' := h.order
  rw [finrank_euclideanSpace]
  unfold bottom at h'
  omega

include h in
theorem complete [Nonempty I] (w : Substitute μ σ β K L) :
    ∃ affine : List (Disk (Space I)), affine.length = a.m ∧
      ∀ Y ∈ targets I, z.est.W * total μ (2*bottom I) (displacement Y) ≤ σ.δ^2 →
      ∃ (F : Jet I → Jet I) (B : Bounds σ (q μ σ.s) F) (V : Implementation B Y (N μ σ.s)),
        B.K = K ∧ B.Y = (fun i => N μ σ.s i Y) ∧ B.β = β ∧
        V.L = L ∧ V.first = w.first ∧ V.affine = affine ∧
        ContinuousOn F {v | q μ σ.s 0 v ≤ B.β} := by
  obtain ⟨A,hA,hb⟩ := h.choose_affine
  obtain ⟨η,ε,b,ha,he⟩ := hb w.g w.residual w.smooth w.support w.blank
  refine ⟨List.ofFn A,List.length_ofFn,?_⟩
  intro Y hy hY
  refine ⟨_,h.bounds w b he Y hy hY,h.implementation w b he Y hy hY A ha hA,
    rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact step_continuous b (displacement_smooth Y) hy (h.bounds w b he Y hy hY) h.dimension_le w.eval

end Ready
end HaefligerThurston.Factor.Concrete
