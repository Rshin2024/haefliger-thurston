import FiniteDirect.AffinePlotStairMesh
import FiniteDirect.AffinePlotStairChain
import FiniteDirect.AffinePlotRate

/-!
# A uniform estimate after staircase subdivision of smooth plots

The diameter of an affine subsimplex is bounded by the diameter of
its vertices. Every normalized ratio therefore has a linear bound
in terms of the dyadic mesh. The common support ball is unchanged.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Rapid Refinement.Tuples Finsupp

variable {m n p k : ℕ} {δ : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bary_near {v : Fin (p+1) → Point n} (q : Point n) (t : Point p)
    (h : ∀ i, dist q.val (v i).val ≤ δ) :
    dist q.val (bary v t).val ≤ δ := by
  change dist q.val (mix (fun i => (v i).val) t.val) ≤ _
  rw [dist_eq_norm,← mix_const q.val t,← mix_sub,mix_apply]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i, t.val i * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_of_nonneg (positive t i),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (h i) (positive t i)
    _ = δ := by rw [← Finset.sum_mul,weights,one_mul]

lemma bary_close {v : Fin (p+1) → Point n} (t u : Point p)
    (h : ∀ i j, dist (v i).val (v j).val ≤ δ) :
    dist (bary v t).val (bary v u).val ≤ δ := by
  apply bary_near
  intro i
  rw [dist_comm]
  exact bary_near _ _ (h i)

lemma narrow_diameter {v : Fin (p+1) → Point n} (h : Narrow p δ (List.ofFn v)) (hd : 0 ≤ δ)
    (t u : Point p) : dist (bary v t).val (bary v u).val ≤ p * δ := by
  apply bary_close
  intro i j
  have e := diameter h.2 hd (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩) (v j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  rwa [List.length_ofFn,Nat.add_sub_cancel] at e

lemma standard_steps (l : List (Point n)) : Steps 1 l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact List.IsChain.cons ih (fun y _ => point_dist x y)

lemma standard_mesh (n k : ℕ) :
    Built word (Narrow n ((1/2:ℝ)^k)) (2^(n*k)) (mesh n k (standard n)) := by
  have h := mesh_narrow (p:=n) (l:=List.ofFn (corner : Fin (n+1) → Point n)) (δ:=1)
    ⟨List.length_ofFn,standard_steps _⟩ k
  rwa [mul_one] at h

def Bounded (b : ℕ) (σ : Plot E n) := ∀ t, Inside (σ.val t).val b

def Ready (b r : ℕ) (C : ℝ) (σ : Plot E n) := Bounded b σ ∧ Controlled r C σ

def Tight (b r : ℕ) (δ : ℝ) (σ : Plot E n) :=
  Bounded b σ ∧ ∀ t s, gauge (σ.val t * (σ.val s)⁻¹) r ≤ δ

variable {b r : ℕ} {C : ℝ} {σ : Plot E n}

lemma Bounded.pull (h : Bounded b σ) (v : Fin (p+1) → Point n) : Bounded b (σ.pull v) := by
  intro t
  rw [Plot.pull_apply]
  have e := (h (bary v t)).mul (h (v (Fin.last p))).inv
  rwa [max_self] at e

lemma Ready.to_tight (h : Ready b r C σ) (hc : 0 ≤ C)
    {v : Fin (p+1) → Point n} (hv : Narrow p δ (List.ofFn v)) (hd : 0 ≤ δ) :
    Tight b r (C * (p * δ)) (σ.pull v) := by
  refine ⟨h.1.pull _,?_⟩
  intro t u
  rw [Plot.pull_ratio]
  exact (h.2 _ _).trans (mul_le_mul_of_nonneg_left (narrow_diameter hv hd t u) hc)

theorem tight_one (h : Ready b r C σ) (hc : 0 ≤ C) (k : ℕ) :
    Built atom (Tight b r (C * (n * (1/2)^k))) (2^(n*k)) (split n k (atom σ)) := by
  rw [split_atom]
  apply (standard_mesh n k).map
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [draw_vector]
  exact .atom (h.to_tight hc hl (by positivity))

end FiniteOrderTools.AffinePlot.Stairs
