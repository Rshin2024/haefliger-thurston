import FiniteCritical.HurBasic

/-!
The stick-breaking map from the cube to the closed simplex. Its fibers
over interior points are singletons, and the preimage of the simplex
boundary is exactly the cubical boundary. All statements include dimension zero.
-/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped unitInterval Topology

namespace Sticks
variable {k : ℕ}

/-- Reserve mass 1−t at the first vertex and distribute the remaining
mass t according to the smaller simplex. -/
def join (t : I) (x : S k) : S (k+1) := by
  refine ⟨Fin.cons (α:=fun _ => ℝ) (1-t.val) (fun i => t.val * x.val i),?_,?_⟩
  · exact Fin.forall_fin_succ.mpr ⟨sub_nonneg.mpr t.property.2,
      fun i => by rw [Fin.cons_succ]; exact mul_nonneg t.property.1 (x.property.1 _)⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, x.property.2, mul_one,
      sub_add_cancel]

lemma first (t : I) (x : S k) : (join t x).val 0 = 1-t.val := by simp [join]
lemma later (t : I) (x : S k) (i : Fin (k+1)) :
    (join t x).val i.succ = t.val * x.val i := by simp [join]

lemma rim (t : I) (x : S k) : Rim (join t x) ↔ (t = 0 ∨ t = 1) ∨ Rim x := by
  constructor
  · rintro ⟨j,h⟩
    cases j using Fin.cases with
    | zero =>
      rw [first, sub_eq_zero] at h
      exact .inl (.inr (Subtype.ext h.symm))
    | succ i =>
      rw [later, mul_eq_zero] at h
      exact h.elim (fun e => .inl (.inl (Subtype.ext e))) (fun e => .inr ⟨i,e⟩)
  · rintro ((rfl|rfl)|⟨i,h⟩)
    · exact ⟨(0 : Fin (k+1)).succ, (later _ _ _).trans (zero_mul _)⟩
    · exact ⟨0,(first _ _).trans (sub_self _)⟩
    · exact ⟨i.succ, by rw [later,h,mul_zero]⟩

lemma continuity {X : Type} [TopologicalSpace X] {u : X → I} {v : X → S k}
    (h : Continuous u) (g : Continuous v) : Continuous (fun x => join (u x) (v x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const.sub h.subtype_val
  | succ i =>
    simp only [Fin.cons_succ]
    exact h.subtype_val.mul ((continuous_apply i).comp g.subtype_val)

def weights : (k : ℕ) → B k → S k
  | 0, _ => stdSimplex.vertex 0
  | k+1, u => join (u 0) (weights k (fun i => u i.succ))

lemma continuous (k : ℕ) : Continuous (weights k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuity (continuous_apply 0)
      (ih.comp (continuous_pi (fun i => continuous_apply i.succ)))

lemma single (x : S 0) : x = stdSimplex.vertex 0 := by
  apply Subtype.ext
  funext i
  rw [show i = 0 from (Subsingleton.elim (α:=Fin 1) _ _)]
  have q := x.property.2
  rw [Fin.sum_univ_one] at q
  exact q.trans (by simp)

lemma split (x : S (k+1)) : ∃ t : I, ∃ y : S k, join t y = x := by
  let a := ∑ i : Fin (k+1), x.val i.succ
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => x.property.1 i.succ)
  have hx : x.val 0 + a = 1 := (Fin.sum_univ_succ x.val).symm.trans x.property.2
  have h₁ : a ≤ 1 := (le_add_of_nonneg_left (x.property.1 0)).trans hx.le
  let t : I := ⟨a,ha,h₁⟩
  have q : ∃ y : S k, ∀ i, a * y.val i = x.val i.succ := by
    by_cases h : a = 0
    · refine ⟨stdSimplex.vertex 0,fun i => ?_⟩
      rw [h, zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
        (f:=fun i : Fin (k+1) => x.val i.succ)
        (fun j _ => x.property.1 j.succ)).mp h i (Finset.mem_univ i)).symm
    · let f := fun i : Fin (k+1) => x.val i.succ / a
      have sum : ∑ i, f i = 1 := by
        unfold f
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ h
      exact ⟨⟨f,fun i => div_nonneg (x.property.1 _) ha,sum⟩,fun i => mul_div_cancel₀ _ h⟩
  obtain ⟨y,e⟩ := q
  refine ⟨t,y,Subtype.ext (funext fun j => ?_)⟩
  cases j using Fin.cases with
  | zero => exact (first t y).trans (sub_eq_iff_eq_add.mpr hx.symm)
  | succ i => exact (later t y i).trans (e i)

lemma onto (k : ℕ) : Function.Surjective (weights k) := by
  induction k with
  | zero =>
    intro x
    exact ⟨Fin.elim0,(single x).symm⟩
  | succ k ih =>
    intro x
    obtain ⟨t,y,rfl⟩ := split x
    obtain ⟨u,rfl⟩ := ih y
    refine ⟨Fin.cons (α:=fun _ => I) t u,?_⟩
    simp only [weights, Fin.cons_zero, Fin.cons_succ]

lemma rim_iff (k : ℕ) (u : B k) : Rim (weights k u) ↔ u ∈ Cube.boundary (Fin k) := by
  induction k with
  | zero =>
    constructor
    · rintro ⟨i,h⟩
      have q := (weights 0 u).property.2
      rw [Fin.sum_univ_one] at q
      rw [show i = 0 from (Subsingleton.elim (α:=Fin 1) _ _), q] at h
      exact (one_ne_zero h).elim
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
  | succ k ih =>
    rw [weights, rim, ih]
    exact (Fin.exists_fin_succ (P:=fun i => u i = 0 ∨ u i = 1)).symm

lemma unique (k : ℕ) (u v : B k) (h : weights k u = weights k v)
    (b : ¬ Rim (weights k u)) : u = v := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [weights,weights] at h
    rw [weights,rim] at b
    have e : (u 0).val = (v 0).val := by
      have t := congrArg (fun w : S (k+1) => w.val 0) h
      rw [first, first] at t
      exact sub_right_injective t
    have hp : (u 0).val ≠ 0 := fun eq => b (.inl (.inl (Subtype.ext eq)))
    have r : weights k (fun i => u i.succ) = weights k (fun i => v i.succ) := by
      apply Subtype.ext
      funext i
      have t := congrArg (fun w : S (k+1) => w.val i.succ) h
      rw [later, later, ← e] at t
      exact mul_left_cancel₀ hp t
    have d := ih _ _ r (fun h' => b (.inr h'))
    funext j
    cases j using Fin.cases with
    | zero => exact Subtype.ext e
    | succ i => exact congrFun d i

end Sticks

def box (k : ℕ) : C(B k,S k) := ⟨Sticks.weights k, Sticks.continuous k⟩

lemma box_surjective (k : ℕ) : Function.Surjective (box k) := Sticks.onto k

lemma box_quotient (k : ℕ) : Topology.IsQuotientMap (box k) :=
  .of_surjective_continuous (box_surjective k) (box k).continuous

variable {k : ℕ}

lemma box_rim_iff (u : B k) : Rim (box k u) ↔ u ∈ Cube.boundary (Fin k) :=
  Sticks.rim_iff _ _

lemma box_rim (u : B k) (h : u ∈ Cube.boundary (Fin k)) : Rim (box k u) :=
  (box_rim_iff _).mpr h

lemma box_unique {u v : B k} (e : box k u = box k v) (h : ¬ Rim (box k u)) :
    u = v := Sticks.unique _ _ _ e h

end FiniteOrderTools.Hur
