import CellsBasic
import Mathlib.Tactic.Linarith

/-!
# The two endpoint conditions as one cell extension

The sup norm identifies the boundary of a cell one dimension higher
with two endpoint caps and the product of the old boundary with the
interval. Glue the prescribed maps there and fill once.
-/

noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

variable {Y : Type} [TopologicalSpace Y] {j : ℕ}

namespace Prism

/-- The first coordinate of the larger cube is the rescaled time. -/
def pack (x : Fin j → ℝ) (t : I) : Fin (j + 1) → ℝ :=
  Fin.cons (2 * t.val - 1) x

lemma pack_norm (x : Fin j → ℝ) (t : I) :
    ‖pack x t‖ = max ‖x‖ |2 * t.val - 1| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (le_max_left _ _))).mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => simp [pack, Real.norm_eq_abs]
    | succ i => simpa [pack] using (norm_le_pi_norm x i).trans (le_max_left _ |2 * t.val - 1|)
  · refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) ?_
    · intro i
      simpa [pack] using norm_le_pi_norm (pack x t) i.succ
    · simpa [pack, Real.norm_eq_abs] using norm_le_pi_norm (pack x t) 0

lemma time_bound (t : I) : |2 * t.val - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [t.property.1, t.property.2]

def join (j : ℕ) : C(Cell j × I, Cell (j + 1)) :=
  ⟨fun p => ⟨pack p.1.val p.2, mem_closedBall_zero_iff.mpr (by
      rw [pack_norm]
      exact max_le (mem_closedBall_zero_iff.mp p.1.property) (time_bound _))⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [pack, Fin.cons_zero]
      exact (continuous_const.mul continuous_snd.subtype_val).sub continuous_const
    | succ i =>
      simp only [pack, Fin.cons_succ]
      exact (continuous_apply i).comp continuous_fst.subtype_val⟩

def split (j : ℕ) : C(Cell (j + 1), Cell j × I) :=
  ⟨fun z =>
    (⟨fun i => z.val i.succ, mem_closedBall_zero_iff.mpr
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (norm_le_pi_norm z.val i.succ).trans (mem_closedBall_zero_iff.mp z.property))⟩,
     ⟨(z.val 0 + 1) / 2, by
      have h := (norm_le_pi_norm z.val 0).trans (mem_closedBall_zero_iff.mp z.property)
      rw [Real.norm_eq_abs, abs_le] at h
      constructor <;> linarith [h.1, h.2]⟩), by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val) _) ?_
    exact (((continuous_apply 0).comp continuous_subtype_val).add
      continuous_const).div_const _ |>.subtype_mk _⟩

lemma split_join (x : Cell j) (t : I) : split j (join j (x, t)) = (x, t) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · funext i
    rfl
  · change (2 * t.val - 1 + 1) / 2 = t.val
    linarith

lemma join_split (z : Cell (j + 1)) : join j (split j z) = z := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero =>
    change 2 * ((z.val 0 + 1) / 2) - 1 = z.val 0
    linarith
  | succ i => rfl

def shell (j : ℕ) : Set (Cell j × I) :=
  {p | p.1.val ∈ sphere (0 : Fin j → ℝ) 1} ∪ {p | p.2 = 0} ∪ {p | p.2 = 1}

lemma boundary (x : Cell j) (t : I) :
    (join j (x, t)).val ∈ sphere (0 : Fin (j + 1) → ℝ) 1 ↔ (x, t) ∈ shell j := by
  change pack x.val t ∈ sphere (0 : Fin (j + 1) → ℝ) 1 ↔
    (x.val ∈ sphere (0 : Fin j → ℝ) 1 ∨ t = 0) ∨ t = 1
  have hx := mem_closedBall_zero_iff.mp x.property
  have ht := time_bound t
  rw [mem_sphere_zero_iff_norm, pack_norm, mem_sphere_zero_iff_norm]
  constructor
  · intro e
    rcases le_total |2 * t.val - 1| ‖x.val‖ with h | h
    · exact .inl (.inl ((max_eq_left h).symm.trans e))
    rw [max_eq_right h] at e
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp e with a | a
    · right
      apply Subtype.ext
      change t.val = (1 : ℝ)
      linarith
    left
    right
    apply Subtype.ext
    change t.val = (0 : ℝ)
    linarith
  · rintro ((e | rfl) | rfl)
    · rw [e, max_eq_left ht]
    · simpa using max_eq_right hx
    · norm_num [max_eq_right hx]

open scoped Classical

variable (b : C(Cell j, Y × Y)) (a : C(Skin j, C(I, Y)))

/-- Away from the side the formula uses a cap. Only its restriction
to the shell enters the argument. -/
def assign (p : Cell j × I) : Y :=
  if e : p.1.val ∈ sphere (0 : Fin j → ℝ) 1 then a ⟨_, e⟩ p.2
  else if p.2 = 0 then (b p.1).1 else (b p.1).2

lemma side (z : Skin j) (t : I) : assign b a (inc j z, t) = a z t :=
  dite_eq_left z.property

variable (h : ∀ z, endpoints (a z) = b (inc j z))
include h

lemma cap_zero (u : Cell j) : assign b a (u, 0) = (b u).1 := by
  by_cases e : u.val ∈ sphere (0 : Fin j → ℝ) 1
  · exact (side b a ⟨u.val, e⟩ 0).trans (congrArg Prod.fst (h ⟨u.val, e⟩))
  simp only [assign, dite_eq_right e]
  simp

lemma cap_one (u : Cell j) : assign b a (u, 1) = (b u).2 := by
  by_cases e : u.val ∈ sphere (0 : Fin j → ℝ) 1
  · exact (side b a ⟨u.val, e⟩ 1).trans (congrArg Prod.snd (h ⟨u.val, e⟩))
  simp only [assign, dite_eq_right e]
  simp

/-- The two endpoint equations allow pasting on three closed sets,
without a separation hypothesis on Y. -/
lemma on_shell : ContinuousOn (assign b a) (shell j) := by
  let S : Set (Cell j × I) := {p | p.1.val ∈ sphere (0 : Fin j → ℝ) 1}
  have hs : IsClosed S := isClosed_sphere.preimage continuous_fst.subtype_val
  have h₀ : IsClosed {p : Cell j × I | p.2 = 0} := isClosed_eq continuous_snd continuous_const
  have h₁ : IsClosed {p : Cell j × I | p.2 = 1} := isClosed_eq continuous_snd continuous_const
  have cs : ContinuousOn (assign b a) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let r : S → Skin j := fun p => ⟨p.val.1.val, p.property⟩
    have cr : Continuous r := continuous_subtype_val.fst.subtype_val.subtype_mk _
    have e : S.domRestrict (assign b a) = (fun p : S => a (r p) p.val.2) :=
      funext fun p => side b a (r p) p.val.2
    rw [e]
    exact (a.continuous.comp cr).eval continuous_subtype_val.snd
  have c₀ : ContinuousOn (assign b a) {p : Cell j × I | p.2 = 0} := by
    apply (b.continuous.comp continuous_fst).fst.continuousOn.congr
    rintro ⟨u, t⟩ (e : t = 0)
    subst t
    exact cap_zero b a h u
  have c₁ : ContinuousOn (assign b a) {p : Cell j × I | p.2 = 1} := by
    apply (b.continuous.comp continuous_fst).snd.continuousOn.congr
    rintro ⟨u, t⟩ (e : t = 1)
    subst t
    exact cap_one b a h u
  exact (cs.union_of_isClosed c₀ hs h₀).union_of_isClosed c₁ (hs.union h₀) h₁

end Prism

open Prism

/-- A boundary extension in dimension j + 1 solves the lifting problem
for both endpoints of a path over a j-cell, including the vertex case. -/
lemma endpoints_fill
    (hf : ∀ a : C(Skin (j + 1), Y), ∃ g : C(Cell (j + 1), Y), ∀ z, g (inc (j + 1) z) = a z)
    (b : C(Cell j, Y × Y)) (a : C(Skin j, C(I, Y)))
    (h : ∀ t, endpoints (a t) = b (inc j t)) :
    ∃ H : C(Cell j, C(I, Y)), (∀ t, H (inc j t) = a t) ∧ ∀ u, endpoints (H u) = b u := by
  let p := (Prism.split j).comp (inc (j + 1))
  have hp : Set.MapsTo p Set.univ (shell j) := by
    intro z _
    apply (boundary (p z).1 (p z).2).mp
    change (Prism.join j (Prism.split j (inc (j + 1) z))).val ∈ sphere (0 : Fin (j + 1) → ℝ) 1
    rw [join_split]
    exact z.property
  let c : C(Skin (j + 1), Y) :=
    ⟨assign b a ∘ p, continuousOn_univ.mp ((on_shell b a h).comp p.continuous.continuousOn hp)⟩
  obtain ⟨g, hg⟩ := hf c
  have agree (u : Cell j) (t : I) (e : (u, t) ∈ shell j) :
      g (Prism.join j (u, t)) = assign b a (u, t) := by
    let z : Skin (j + 1) := ⟨(Prism.join j (u, t)).val, (boundary u t).mpr e⟩
    exact (hg z).trans (congrArg (assign b a) (split_join u t))
  refine ⟨(g.comp (Prism.join j)).curry, ?_, ?_⟩
  · intro z
    apply ContinuousMap.ext
    intro t
    exact (agree (inc j z) t (.inl (.inl z.property))).trans (side b a z t)
  · intro u
    exact Prod.ext ((agree u 0 (.inl (.inr rfl))).trans (cap_zero b a h u))
      ((agree u 1 (.inr rfl)).trans (cap_one b a h u))

end HaefligerThurston.Cells
