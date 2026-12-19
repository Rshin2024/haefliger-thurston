import KoszulDescent

/-!
# Polynomial descent through a lower-order perturbation

Each operator in a correction list has the form 1-aT. The operators
commute. Each list is finite, and no direct-sum splitting of the
filtration is needed.
-/
noncomputable section
namespace HaefligerThurston.Koszul
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def step (T : Module.End R M) (a : R) : Module.End R M := 1 - a • T
def steps (T : Module.End R M) : List R → Module.End R M
  | [] => 1
  | a :: l => (steps T l) * step T a
variable (T : Module.End R M)

lemma step_apply (a : R) (x : M) : step T a x = x - a • T x := rfl
lemma steps_nil (x : M) : steps T [] x = x := rfl
lemma steps_cons (a : R) (l : List R) (x : M) : steps T (a::l) x = steps T l (step T a x) := rfl

lemma steps_append (l k : List R) (x : M) : steps T (l++k) x = steps T k (steps T l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l h => rw [List.cons_append,steps_cons,steps_cons,h]

lemma step_comm (a b : R) (x : M) : step T a (step T b x) = step T b (step T a x) := by
  simp only [step_apply,map_sub,map_smul,smul_sub]
  rw [smul_comm a b]
  abel

lemma step_list (a : R) (k : List R) (x : M) :
    step T a (steps T k x) = steps T k (step T a x) := by
  induction k generalizing x with
  | nil => rfl
  | cons b k ih => rw [steps_cons,steps_cons,ih,step_comm T a b]

lemma steps_comm (l k : List R) (x : M) :
    steps T l (steps T k x) = steps T k (steps T l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [steps_cons,steps_cons,step_list,ih]

lemma steps_fixed {x : M} (h : T x = 0) (l : List R) : steps T l x = x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [steps_cons,step_apply,h,smul_zero,sub_zero,ih]

variable (Z : Submodule R M) (hz : ∀ z ∈ Z, T z = 0)

def reachable (hz : ∀ z ∈ Z, T z = 0) : Submodule R M where
  carrier := {x | ∃ l, steps T l x ∈ Z}
  zero_mem' := ⟨[], Z.zero_mem⟩
  add_mem' := by
    rintro x y ⟨l,hx⟩ ⟨k,hy⟩
    refine ⟨l++k,?_⟩
    rw [steps_append,map_add,map_add,steps_fixed T (hz _ hx),steps_comm T k l,steps_fixed T (hz _ hy)]
    exact Z.add_mem hx hy
  smul_mem' := by
    rintro a x ⟨l,hx⟩
    exact ⟨l,by rw [map_smul];exact Z.smul_mem a hx⟩

lemma descend_step {x : M} (a : R) (h : step T a x ∈ reachable T Z hz) :
    x ∈ reachable T Z hz := by
  obtain ⟨l,h⟩ := h
  exact ⟨a::l,h⟩

end HaefligerThurston.Koszul
