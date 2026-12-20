import FourierGraphSupport
/-!
# Uniform restriction to all ordered affine faces and re-normalization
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
variable {v : Fin (m+1)→Point n}

lemma simplex_size (t : Point n) : ‖t.val‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (positive t i)]
  exact (mem_Icc_of_mem_stdSimplex t.property i).2

def restriction (m r : ℕ) := Gauge.affineCost m r 1

lemma restriction_nn (m r : ℕ) : 0≤restriction m r := Gauge.affine_nn zero_le_one m r

lemma restrict_param (v : Fin (m+1)→Point n) :
    Parametric (restriction m) (fun t (_ : Ω ι) => bary v t) := by
  have h (i) : Gauge.Extension 1 (fun _ => 1) (fun (_:Point m) (_:Space ι) => (v i).val) := by
    apply Gauge.Extension.const contDiff_const
    intro r x j _
    by_cases e : j=0
    · rw [e,norm_iteratedFDeriv_zero,one_mul]
      exact simplex_size _
    rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero,one_mul]
    exact zero_le_one
  exact Gauge.Extension.barycentric (v:=fun i (_:Point m) (_:Space ι) => (v i).val) h

lemma Controlled.pull (h : Controlled d A g) (v : Fin (m+1)→Point n) :
    Controlled d (cost A (restriction m)) (g ∘ bary v) :=
  substitute h (restrict_param v)

def faceCost (A : ℕ→ℝ) (m : ℕ) := mulCost (cost A (restriction m)) (fee A)

lemma face_nn (ha : ∀ r, 0≤A r) (m r : ℕ) : 0≤faceCost A m r :=
  mul_nn (cost_nn ha (restriction_nn _)) (fee_nn ha) _

lemma Smooth.pull (u : Smooth d A (normalizeAt p)) (ha : ∀ r, 0≤A r)
    (hd : 0≤d) (hu : d≤1) (low : d*A 1≤1/2) (v : Fin (m+1)→Point n) :
    Smooth d (faceCost A m) (normalizeAt (p ∘ bary v)) := by
  obtain ⟨g,hg,h⟩ := u
  have q := (h.inverse ha hd hu low).const (bary v (corner 0)) m
  refine ⟨_,?_,(h.pull v).mul q (fee_nn ha) hu⟩
  intro t
  simp only [map_mul,map_inv,Function.comp_apply,hg,normalizeAt,mul_inv_rev,inv_inv,
    ←mul_assoc,inv_mul_cancel_right]

lemma bary_map {Y : Type} (y : Fin (n+1)→Y) (a : Fin (m+1)→Fin (n+1)) (t : Point m) :
    Diagram.Bary.ofWeights y (bary (corner ∘ a) t) = Diagram.Bary.ofWeights (y ∘ a) t := by
  apply Diagram.Bary.ext
  funext f
  simp only [Diagram.Bary.ofWeights,bary_at,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

lemma sample_map {Y : Type} (F : Model ι Y) (y : Fin (n+1)→Y) (a : Fin (m+1)→Fin (n+1)) :
    sample F (y ∘ a) = sample F y ∘ bary (corner ∘ a) := by
  funext t
  rw [Function.comp_apply,sample,sample,bary_map]

end HaefligerThurston.Fourier.Graph
