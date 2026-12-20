import PathsFlag
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Step functions on a finite flag

A subspace is encoded by its principal lower set in the poset of
subspaces. Their characteristic functions are linearly independent,
even across distinct flags. This makes the decoded operator intrinsic
to its vertex, hence identical on every shared face.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open Finsupp
open scoped Classical

variable {S : Type} [PartialOrder S]

def chi (V : S) (U : S) : ℝ := if U ≤ V then 1 else 0

lemma independent (S : Type) [PartialOrder S] : LinearIndependent ℝ (chi (S:=S)) := by
  apply linearIndependent_iff.mpr
  intro l e
  by_contra h
  obtain ⟨x,hx,w⟩ := l.support.exists_maximal (Finsupp.support_nonempty_iff.mpr h)
  have r := congrFun e x
  rw [linearCombination_apply,Finsupp.sum,Finset.sum_apply,Finset.sum_eq_single_of_mem x hx] at r
  · simp [chi] at r
    exact Finsupp.mem_support_iff.mp hx r
  · intro y hy ne
    have a : ¬ x ≤ y := fun b => ne (le_antisymm (w hy b) b)
    simp [chi,a]

lemma interpolate {B : Type} [AddCommGroup B] [Module ℝ B] (f : S → B) :
    ∃ g : (S → ℝ) →ₗ[ℝ] B, ∀ V, g (chi V) = f V := by
  obtain ⟨g,e⟩ := LinearMap.exists_extend ((linearCombination ℝ f).comp (independent S).repr)
  refine ⟨g,fun V => ?_⟩
  let x : Submodule.span ℝ (Set.range (chi (S:=S))) :=
    ⟨chi V,Submodule.subset_span (Set.mem_range_self _)⟩
  have a := LinearMap.congr_fun e x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,(independent S).repr_eq_single V x rfl,
    linearCombination_single,one_smul] at a
  exact a

variable {vs : List S} {f g : S → ℝ} {V : S}

/-- Values depend only on membership in the flag's principal lower sets. -/
def Step (vs : List S) (f : S → ℝ) :=
  ∀ U W, (∀ V ∈ vs, U ≤ V ↔ W ≤ V) → f U = f W

lemma Step.constant (vs : List S) (a : ℝ) : Step vs (fun _ => a) := fun _ _ _ => rfl
lemma Step.one (vs : List S) : Step vs (1 : S → ℝ) := Step.constant _ _
lemma Step.function (e : Step vs f) (a : ℝ → ℝ) : Step vs (fun U => a (f U)) :=
  fun _ _ h => congrArg a (e _ _ h)
lemma Step.pair (e : Step vs f) (b : Step vs g) (a : ℝ → ℝ → ℝ) :
    Step vs (fun U => a (f U) (g U)) := fun _ _ h => congrArg₂ a (e _ _ h) (b _ _ h)
lemma Step.sub (e : Step vs f) (b : Step vs g) : Step vs (f-g) := e.pair b (· - ·)
lemma Step.mul (e : Step vs f) (b : Step vs g) : Step vs (f*g) := e.pair b (· * ·)
lemma Step.indicator (h : V ∈ vs) : Step vs (chi V) := by
  intro U W u;unfold chi;rw [u V h]
lemma Step.widen (e : Step vs f) {ws : List S} (u : vs ⊆ ws) : Step ws f :=
  fun _ _ h => e _ _ (fun _ a => h _ (u a))

variable [OrderTop S]

lemma chi_top : chi (⊤ : S) = 1 := by ext; simp [chi]

def first : List S → S
  | [] => ⊤
  | V::_ => V

lemma first_le (a : vs.Pairwise (· ≤ ·)) (V : S) (b : V ∈ vs) : first vs ≤ V := by
  cases vs with
  | nil => simp at b
  | cons x xs =>
    rcases List.mem_cons.mp b with rfl|h
    · exact le_rfl
    exact (List.pairwise_cons.mp a).1 V h

lemma le_first {U : S} (e : ∀ x ∈ vs, U ≤ x) : U ≤ first vs := by
  cases vs with
  | nil => exact le_top
  | cons x xs => exact e x (by simp)

def lower (V : S) (vs : List S) (f : S → ℝ) (U : S) :=
  if U ≤ V then f (first vs) else f U

lemma Step.lower_const (a : (V::vs).Pairwise (· ≤ ·)) (e : Step (V::vs) f)
    {U : S} (b : ∀ x ∈ vs, U ≤ x) : lower V vs f U = f (first vs) := by
  unfold lower
  split
  · rfl
  rename_i ne
  apply e
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact iff_of_false ne (fun l => ne ((le_first b).trans l))
  exact iff_of_true (b x m) (first_le (List.pairwise_cons.mp a).2 x m)

lemma Step.reduced (a : (V::vs).Pairwise (· ≤ ·)) (e : Step (V::vs) f) :
    Step vs (lower V vs f) := by
  intro U W h
  by_cases b : ∀ x ∈ vs, U ≤ x
  · rw [e.lower_const a b,e.lower_const a (U:=W) (fun x hx => (h x hx).mp (b x hx))]
  have l : ¬ U ≤ V := fun h => b fun x hx => h.trans ((List.pairwise_cons.mp a).1 x hx)
  have r : ¬ W ≤ V := fun k => b fun x hx =>
    (h x hx).mpr (k.trans ((List.pairwise_cons.mp a).1 x hx))
  rw [lower,lower,ite_eq_right l,ite_eq_right r]
  apply e
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact iff_of_false l r
  exact h x m

lemma Step.split (a : (V::vs).Pairwise (· ≤ ·)) (e : Step (V::vs) f) :
    f = (f V - f (first vs)) • chi V + lower V vs f := by
  ext U
  by_cases b : U ≤ V
  · have d : f U = f V := by
      apply e
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact iff_of_true b le_rfl
      have v := (List.pairwise_cons.mp a).1 x m
      exact iff_of_true (b.trans v) v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,chi,lower,ite_eq_left b,d,mul_one,
      sub_add_cancel]
  simp [chi,lower,b]

lemma Step.empty (e : Step [] f) : f = f ⊤ • chi ⊤ := by
  ext x
  rw [chi_top,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact e _ _ (by simp)

lemma Step.induction {P : (S → ℝ) → Prop} (e : Step vs f) (a : vs.Pairwise (· ≤ ·))
    (base : ∀ V, V ∈ vs ∨ V = ⊤ → ∀ c : ℝ, P (c • chi V))
    (add : ∀ f g, P f → P g → P (f+g)) : P f := by
  induction vs generalizing f with
  | nil => rw [e.empty]; exact base _ (.inr rfl) _
  | cons V vs ih =>
    rw [e.split a]
    exact add _ _ (base _ (.inl (by simp)) _) (ih (e.reduced a)
      (List.pairwise_cons.mp a).2 (fun W h => base W (h.imp_left (List.mem_cons_of_mem _))))

end HaefligerThurston.Paths.Spectrum
