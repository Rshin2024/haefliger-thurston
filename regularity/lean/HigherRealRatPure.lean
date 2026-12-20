import HigherRealRatCartan
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! The exterior-degree bookkeeping needed to compare the two complexes. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open WeightedCE ExteriorAlgebra

variable {L M A B : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {n k : ℕ} {f g : Form L A} {z : E L}

def grade (n : ℕ) : E L →ₗ[ℚ] E L :=
  GradedAlgebra.proj (fun i : ℕ => ⋀[ℚ]^i L) n

lemma grade_same (h : z ∈ W ⊤ n) : grade n z = z := by
  rw [W_top] at h
  exact DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[ℚ]^i L) h

lemma grade_other (h : z ∈ W ⊤ k) (hne : k ≠ n) : grade n z = 0 := by
  rw [W_top] at h
  exact DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[ℚ]^i L) h hne

def Only (n : ℕ) (f : Form L A) := ∀ k, k ≠ n → ∀ z ∈ W ⊤ k, f z = 0

lemma form_ext (h : ∀ k, ∀ z ∈ W ⊤ k, f z = g z) : f = g := by
  apply LinearMap.ext
  refine DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[ℚ]^i L)
    (motive := fun z => f z = g z) ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · intro i z
    exact h i z (by rw [W_top];exact z.property)
  · intro u v i j;rw [map_add,map_add,i,j]

lemma Only.ext (h : Only n f) (k : Only n g) (he : ∀ z ∈ W ⊤ n, f z = g z) : f = g := by
  apply form_ext
  intro i z hz
  by_cases hi : i = n
  · exact he z (hi ▸ hz)
  · rw [h i hi z hz,k i hi z hz]

lemma Only.ext_zero (h : Only 0 f) (k : Only 0 g) (he : f 1 = g 1) : f = g := by
  apply h.ext k
  intro z hz
  rw [W_zero] at hz
  obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hz
  rw [Algebra.algebraMap_eq_smul_one,map_smul,map_smul,he]

lemma Only.zero : Only n (0 : Form L A) := fun _ _ _ _ => rfl

lemma Only.sub (h : Only n f) (k : Only n g) : Only n (f-g) :=
  fun i hi z hz => by rw [LinearMap.sub_apply,h i hi z hz,k i hi z hz,sub_zero]

lemma Only.carry (h : Only n f) (u : M →ₗ[ℚ] L) (v : A →ₗ[ℚ] B) :
    Only n (RationalCE.carry u v f) := by
  intro k hk z hz
  rw [carry_apply,h k hk (outer u z) (WeightedCE.map_mem u (fun _ _ => Submodule.mem_top) hz),map_zero]

lemma Only.post (h : Only n f) (v : A →ₗ[ℚ] B) : Only n (v.comp f) := by
  intro k hk z hz
  rw [LinearMap.comp_apply,h k hk _ hz,map_zero]

lemma Only.insert (h : Only (n+1) f) (x : L) : Only n (iop x f) := by
  intro k hk z hz
  exact h _ (by omega : k+1 ≠ n+1) _ (cons_mem Submodule.mem_top hz)

lemma only_grade (f : Form L A) (n : ℕ) : Only n (f.comp (grade n)) := by
  intro k hk z hz
  rw [LinearMap.comp_apply,grade_other hz hk,map_zero]

lemma Only.project (h : Only n f) : f.comp (grade n) = f := by
  apply (only_grade f n).ext h
  intro z hz;rw [LinearMap.comp_apply,grade_same hz]

variable (r : L →ₗ[ℚ] A →ₗ[ℚ] A)

lemma D_zero (f : Form L A) (hz : z ∈ W ⊤ 0) : D r f z = 0 := by
  rw [W_zero] at hz
  obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hz
  exact D_scalar _ _ _

lemma D_away (h : ∀ z ∈ W ⊤ n, f z = 0) (hz : z ∈ W ⊤ (n+1)) : D r f z = 0 := by
  induction n generalizing f z with
  | zero =>
    refine W_succ_induction (P := fun z => D r f z = 0) hz ?_ ?_
    · intro x _ u hu
      rw [D_cons,adj_apply,h u hu,map_zero,h _ (act_mem stable_top x hu),D_zero _ _ hu,
        sub_zero,sub_zero]
    · intro a b i j; rw [map_add,i,j,add_zero]
  | succ n ih =>
    refine W_succ_induction (P := fun z => D r f z = 0) hz ?_ ?_
    · intro x _ u hu
      have hi : ∀ w ∈ W ⊤ n, iop x f w = 0 :=
        fun w hw => h _ (cons_mem Submodule.mem_top hw)
      rw [D_cons,adj_apply,h u hu,map_zero,h _ (act_mem stable_top x hu),ih hi hu,
        sub_zero,sub_zero]
    · intro a b i j; rw [map_add,i,j,add_zero]

lemma Only.differential (h : Only n f) : Only (n+1) (D r f) := by
  intro k hk z hz
  cases k with
  | zero => exact D_zero r f hz
  | succ k => exact D_away r (h k (by omega)) hz

lemma D_grade (h : Only (n+1) (D r f)) : D r (f.comp (grade n)) = D r f := by
  apply ((only_grade _ _).differential r).ext h
  intro z hz
  have k : ∀ w ∈ W ⊤ n, (f.comp (grade n) - f) w = 0 := by
    intro w hw
    rw [LinearMap.sub_apply,LinearMap.comp_apply,grade_same hw,sub_self]
  have he := D_away r k hz
  rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at he

end HaefligerThurston.RationalCE
