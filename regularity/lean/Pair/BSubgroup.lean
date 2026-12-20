import Pair.BBase
import Pair.CGroup
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Logic.Equiv.List

/-! Restrict a finite bar test to its countable subgroup with a common support ball. -/
noncomputable section
namespace HTPair.B

open Metric
open scoped Classical

variable {d : Shape}

/-- Every element of the generated group is represented by a finite signed word. -/
private theorem countable_generated {A : Type} [Group A] (s : Set A) (hs : s.Finite) :
    Countable (Subgroup.closure s) := by
  have : Countable s := hs.countable.to_subtype
  let letter (b : Bool × s) : A := if b.1 then b.2.val else b.2.val⁻¹
  let eval (l : List (Bool × s)) : A := (l.map letter).prod
  change (↑(Subgroup.closure s) : Set A).Countable
  refine (Set.countable_range eval).mono ?_
  intro x hx
  change x ∈ Subgroup.closure s at hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left a ha b _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨(true, ⟨a,ha⟩) :: l, rfl⟩
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨(false, ⟨a,ha⟩) :: l, rfl⟩

private theorem generated_bounds (s : Set (Maps d)) (hs : s.Finite)
    (hu : ∀ a ∈ s, uniformD a) :
    (∀ g : Subgroup.closure s, uniformD g.val) ∧
    ∃ R : ℝ, ∀ (g : Subgroup.closure s) (m : ℕ),
      Critical.Shift.Supported (closedBall (0 : E d) R) (g.val m) := by
  have : Finite s := hs.to_subtype
  choose C hC hctrl using fun a : s => hu a.val a.property
  obtain ⟨R,hR⟩ := (Set.finite_range C).bddAbove
  have gen (a : Maps d) (ha : a ∈ s) (m : ℕ) :
      Critical.Shift.Supported (closedBall (0 : E d) R) (a m) :=
    (hctrl ⟨a,ha⟩ m).1.supp.mono
      (closedBall_subset_closedBall (hR (Set.mem_range_self (⟨a,ha⟩ : s))))
  constructor
  · rintro ⟨g,hg⟩
    change uniformD g
    induction hg using Subgroup.closure_induction with
    | mem a ha => exact hu a ha
    | one => exact uniformD_one
    | mul _ _ _ _ ih ik => exact ih.mul ik
    | inv _ _ ih => exact ih.inv
  · refine ⟨R, ?_⟩
    rintro ⟨g,hg⟩ m
    change Critical.Shift.Supported _ (g m)
    induction hg using Subgroup.closure_induction with
    | mem a ha => exact gen a ha m
    | one => exact Critical.Shift.Supported.one _
    | mul _ _ _ _ ih ik => exact ih.mul ik
    | inv _ _ ih => exact ih.inv

private theorem commute_of_disjoint {g h : Maps d}
    (hs : ∀ n x, g n x = x ∨ h n x = x) : g*h = h*g := by
  funext n
  apply Equiv.ext
  intro x
  change g n (h n x) = h n (g n x)
  by_cases e : g n x = x
  · rw [e]
    by_cases e' : h n x = x
    · rw [e', e]
    exact (hs n (h n x)).resolve_right (fun a => e' ((h n).injective a))
  · rw [(hs n x).resolve_left e]
    exact ((hs n (g n x)).resolve_left (fun a => e ((g n).injective a))).symm

/-- Outside the subgroup the cochain vanishes, including on all inactive tuples. -/
private def extend (G : Subgroup (Maps d)) (ω : (Fin d.p → G) → ℝ)
    (b : Fin d.p → Maps d) : ℝ :=
  if hb : ∀ i, b i ∈ G then ω (fun i => ⟨b i, hb i⟩) else 0

private theorem extend_subtype (G : Subgroup (Maps d)) (ω : (Fin d.p → G) → ℝ)
    (b : Fin d.p → G) : extend G ω (G.subtype ∘ b) = ω b := by
  rw [extend, dite_eq_left (show ∀ i, (G.subtype ∘ b) i ∈ G from fun i => (b i).property)]
  exact congrArg ω (funext fun _ => Subtype.ext rfl)

private theorem extend_face (G : Subgroup (Maps d)) (ω : (Fin d.p → G) → ℝ)
    (b : Fin (d.p+1) → G) (j : Fin (d.p+2)) :
    extend G ω (M.face j (G.subtype ∘ b)) = ω (M.face j b) := by
  have he : M.face j (G.subtype ∘ b) = G.subtype ∘ M.face j b := by
    funext i
    simp only [Function.comp_apply, M.face]
    split_ifs <;> rfl
  rw [he, extend_subtype]

/-- A profile detector on countable groups suffices for the finite bar test. -/
theorem gdetect_of_profile {d : Shape}
    (det : ∀ (G : Type) [Group G] [Countable G] (F : Fin d.p → G) (flatG : G → Prop),
      (∀ i j, F i * F j = F j * F i) → ∀ P : Dynamics d G, TensorData P F flatG → Detect F flatG) :
    GDetect d := by
  intro F f hF _ hs he ht H hH
  let s : Set (Maps d) := ↑H ∪ Set.range F
  have hfin : s.Finite := H.finite_toSet.union (Set.finite_range F)
  have hu : ∀ a ∈ s, uniformD a := by
    rintro a (ha | ⟨i,rfl⟩)
    · exact hH a ha
    · exact hF i
  let G := Subgroup.closure s
  have : Countable G := countable_generated s hfin
  obtain ⟨ub,support⟩ := generated_bounds s hfin hu
  let F' : Fin d.p → G := fun i => ⟨F i, Subgroup.subset_closure (Or.inr (Set.mem_range_self i))⟩
  have hc : ∀ i j, F' i * F' j = F' j * F' i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    exact Subtype.ext (commute_of_disjoint (hs i j hij))
  have trial : Trial f := ht id Filter.tendsto_id
  obtain ⟨P, ⟨profile⟩⟩ := trial G G.subtype ub support F' he
  obtain ⟨ω,bd,hit,zero⟩ :=
    det G F' (fun g => flat (forms g.val)) hc P profile
  refine ⟨extend G ω, ?_, ?_, ?_⟩
  · intro b hb
    let a : Fin (d.p+1) → G := fun i =>
      ⟨b i, Subgroup.subset_closure (Or.inl (hb i))⟩
    change ∑ j : Fin (d.p+2), (-1:ℝ)^j.val * extend G ω (M.face j (G.subtype ∘ a)) = 0
    simp only [extend_face]
    exact bd a
  · intro σ
    exact (extend_subtype G ω (F' ∘ σ)).trans (hit σ)
  · rintro b _ ⟨i,hi⟩
    unfold extend
    split
    · exact zero _ ⟨i,hi⟩
    · rfl

end HTPair.B
