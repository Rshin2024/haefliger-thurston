import FactorParity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative mesh decay for ordered binary centers

The center of an ordered list is the first point averaged with the
center of the tail. Each barycentric weight is at least 2^(-length).
A face inherits its order from the parent simplex.
-/

noncomputable section
namespace HaefligerThurston.Factor.Parity
open List Metric
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

def center : List X → X
  | [] => 0
  | [x] => x
  | x :: y :: l => (1/2 : ℝ) • x + (1/2 : ℝ) • center (y::l)

lemma center_mem {K : Set X} (hc : Convex ℝ K) (l : List X) (hn : l ≠ [])
    (hl : ∀ x ∈ l, x ∈ K) : center l ∈ K := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => exact hl x (mem_cons_self ..)
    | cons y l =>
      rw [center]
      exact hc (hl _ (mem_cons_self ..))
        (ih (cons_ne_nil _ _) (fun z hz => hl _ (mem_cons_of_mem _ hz)))
        (by norm_num) (by norm_num) (by norm_num)

lemma half_dist (x y z : X) :
    dist ((1/2 : ℝ) • x + (1/2 : ℝ) • y) z ≤ (dist x z + dist y z) / 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show (1/2 : ℝ) • x + (1/2 : ℝ) • y - z =
      (1/2 : ℝ) • (x-z) + (1/2 : ℝ) • (y-z) by module]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact le_of_eq (by ring)

def Mesh (l : List X) (D : ℝ) := ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D

def ratio (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^n

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

lemma ratio_lt_one (n : ℕ) : ratio n < 1 :=
  sub_lt_self _ (by positivity)

lemma ratio_mono : Monotone ratio := by
  intro a b hab
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) _

lemma ratio_succ (n : ℕ) : ratio (n+1) = (1 + ratio n) / 2 := by
  unfold ratio
  rw [pow_succ]; ring

lemma Mesh.center_dist {l : List X} {D : ℝ} (h : Mesh l D) (hD : 0 ≤ D)
    {z : X} (hz : z ∈ l) : dist (center l) z ≤ ratio l.length * D := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil =>
      have he := mem_singleton.mp hz
      rw [he, center, dist_self]
      exact mul_nonneg (ratio_nonneg _) hD
    | cons y l =>
      rw [center, length_cons, ratio_succ]
      apply (half_dist ..).trans
      have ht : Mesh (y::l) D :=
        fun a ha c hc => h _ (mem_cons_of_mem _ ha) _ (mem_cons_of_mem _ hc)
      rcases mem_cons.mp hz with rfl | hm
      · have hb : center (y::l) ∈ closedBall z D := by
          apply center_mem (convex_closedBall ..) _ (cons_ne_nil _ _)
          exact fun a ha => h _ (mem_cons_of_mem _ ha) _ (mem_cons_self ..)
        rw [mem_closedBall] at hb
        rw [dist_self]
        nlinarith [mul_nonneg (ratio_nonneg (y::l).length) hD]
      · linarith [h x (mem_cons_self ..) z (mem_cons_of_mem _ hm), ih ht hm]

/-- A contributing refined face has smaller mesh and stays in every convex
set containing the original vertices. -/
lemma split_mesh {n : ℕ} {f : Cochain X} {l : List X} {D : ℝ} (hD : 0 ≤ D)
    (hl : l.length ≤ n) (hd : Mesh l D) (hf : split center n f l = true) :
    ∃ q, f q = true ∧ q.length = l.length ∧ Mesh q (ratio n * D) ∧
      ∀ K : Set X, Convex ℝ K → (∀ x ∈ l, x ∈ K) → ∀ x ∈ q, x ∈ K := by
  induction n generalizing l f with
  | zero =>
    have he : l = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact ⟨[], hf, rfl, by simp [Mesh], fun _ _ h => h⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨[], hf, rfl, by simp [Mesh], fun _ _ h => h⟩
    | cons x l =>
      simp only [split] at hf
      obtain ⟨p, hp, hlen, hfp⟩ := d_witness hf
      have hdp : Mesh p D := fun a ha c hc => hd _ (hp.subset ha) _ (hp.subset hc)
      obtain ⟨q, hq, heq, hdq, hk⟩ := ih (by omega) hdp hfp
      refine ⟨center (x::l) :: q, hq, by rw [length_cons, heq, hlen], ?_, ?_⟩
      · have hc : ∀ y ∈ q, dist y (center (x::l)) ≤ ratio (n+1) * D := by
          apply hk (closedBall (center (x::l)) (ratio (n+1) * D)) (convex_closedBall ..)
          intro y hy
          rw [mem_closedBall, dist_comm]
          exact (hd.center_dist hD (hp.subset hy)).trans
            (mul_le_mul_of_nonneg_right (ratio_mono hl) hD)
        intro a ha z hz
        rcases mem_cons.mp ha with rfl | ha <;> rcases mem_cons.mp hz with rfl | hz
        · rw [dist_self]; exact mul_nonneg (ratio_nonneg _) hD
        · rw [dist_comm]; exact hc _ hz
        · exact hc _ ha
        · exact (hdq _ ha _ hz).trans
            (mul_le_mul_of_nonneg_right (ratio_mono (Nat.le_succ n)) hD)
      · intro K hc hK y hy
        rcases mem_cons.mp hy with rfl | hm
        · exact center_mem hc _ (cons_ne_nil _ _) hK
        · exact hk K hc (fun z hz => hK z (hp.subset hz)) _ hm

lemma refine_mesh {n m : ℕ} {f : Cochain X} {l : List X} {K : Set X} {D : ℝ}
    (hc : Convex ℝ K) (hl : ∀ x ∈ l, x ∈ K) (hn : l.length ≤ n) (hD : 0 ≤ D)
    (hd : Mesh l D) (hf : refine center n m f l = true) :
    ∃ q, f q = true ∧ Mesh q (ratio n ^ m * D) ∧ ∀ x ∈ q, x ∈ K := by
  induction m generalizing l D with
  | zero => exact ⟨l, hf, by simpa using hd, hl⟩
  | succ m ih =>
    obtain ⟨p, hp, heq, hdp, hkp⟩ := split_mesh hD hn hd hf
    rw [pow_succ, mul_assoc]
    exact ih (hkp K hc hl) (heq ▸ hn) (mul_nonneg (ratio_nonneg _) hD) hdp hp

end HaefligerThurston.Factor.Parity
