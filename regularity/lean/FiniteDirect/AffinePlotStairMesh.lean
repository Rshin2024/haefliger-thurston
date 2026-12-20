import FiniteDirect.AffinePlotDyadic
import FiniteDirect.AffinePlotCount
import Mathlib.Data.List.Chain

/-!
# Staircase mesh and width

A staircase edge advances one factor by one original edge. Taking the
midpoint therefore divides every edge bound by two. Iteration retains
the simultaneous width bound with absolute multiplicities.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {m n p k : ℕ} {δ : ℝ}

def Steps (δ : ℝ) (l : List (Point n)) := l.IsChain (fun x y => dist x.val y.val ≤ δ)
def Narrow (p : ℕ) (δ : ℝ) (l : List (Point n)) := l.length = p+1 ∧ Steps δ l

lemma left_step (x y z : Point n) :
    dist (midpoint x z).val (midpoint y z).val = (1/2:ℝ) * dist x.val y.val := by
  change dist ((1/2:ℝ) • x.val + (1/2:ℝ) • z.val) ((1/2:ℝ) • y.val + (1/2:ℝ) • z.val) = _
  rw [dist_add_right,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),dist_eq_norm]

lemma right_step (x y z : Point n) :
    dist (midpoint z x).val (midpoint z y).val = (1/2:ℝ) * dist x.val y.val := by
  change dist ((1/2:ℝ) • z.val + (1/2:ℝ) • x.val) ((1/2:ℝ) • z.val + (1/2:ℝ) • y.val) = _
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),dist_eq_norm]

lemma path_steps {xs ys : List (Point n)} {us} (h : Tuples.Path xs ys us)
    (a : Steps δ xs) (b : Steps δ ys) : Steps (1/2*δ) (us.map middle) := by
  induction h with
  | last => exact .singleton _
  | @first x y xs ys us h ih =>
    cases xs with
    | nil => cases h
    | cons z zs =>
      obtain ⟨v,rfl⟩ := h.start
      obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp a
      apply List.isChain_cons_cons.mpr
      refine ⟨?_,ih hb b⟩
      exact (left_step x z y).trans_le (mul_le_mul_of_nonneg_left ha (by norm_num))
  | @second x y xs ys us h ih =>
    cases ys with
    | nil => cases h
    | cons z zs =>
      obtain ⟨v,rfl⟩ := h.start
      obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp b
      apply List.isChain_cons_cons.mpr
      refine ⟨?_,ih a hb⟩
      exact (right_step y z x).trans_le (mul_le_mul_of_nonneg_left ha (by norm_num))

lemma narrow_path {l : List (Point n)} {us} (h : StairPath l us) (hl : Narrow p δ l) :
    Narrow p (1/2*δ) (us.map middle) := by
  refine ⟨by rw [List.length_map,h.length,hl.1],?_⟩
  obtain ⟨u,x,v,rfl,hp⟩ := h
  obtain ⟨a,b⟩ := List.isChain_split.mp hl.2
  exact path_steps hp a b

lemma step_narrow {l : List (Point n)} (hl : Narrow p δ l) :
    Built word (Narrow p (1/2*δ)) (2^p) (step n (word l)) := by
  cases l with
  | nil => have := hl.1; simp at this
  | cons x xs =>
    have e : xs.length = p := Nat.succ.inj hl.1
    rw [step,AddMonoidHom.comp_apply,divide_cons,← e]
    exact (staircase_count x xs).reindex_word middle (fun _ h => narrow_path h (e.symm ▸ hl))

theorem mesh_narrow {l : List (Point n)} (hl : Narrow p δ l) (k : ℕ) :
    Built word (Narrow p ((1/2)^k*δ)) (2^(p*k)) (mesh n k (word l)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,mul_zero,pow_zero,mesh_zero]
    exact .atom hl
  | succ k ih =>
    rw [mesh_succ,Nat.mul_succ,pow_add (2:ℕ),pow_succ',mul_assoc]
    exact ih.substitute (step n) (fun _ h => step_narrow h)

lemma diameter {l : List (Point n)} (h : Steps δ l) (hδ : 0 ≤ δ) :
    ∀ x ∈ l, ∀ y ∈ l, dist x.val y.val ≤ ((l.length - 1 : ℕ) : ℝ) * δ := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp h
      have hh := ih ht
      intro a ha b hb
      simp only [List.length_cons,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh ⊢
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rw [dist_self]
        positivity
      · exact (dist_triangle _ y.val _).trans (by linarith [hh y (List.mem_cons_self ..) b hb'])
      · rw [dist_comm]
        exact (dist_triangle _ y.val _).trans (by linarith [hh y (List.mem_cons_self ..) a ha'])
      · linarith [hh a ha' b hb']

end FiniteOrderTools.AffinePlot.Stairs
