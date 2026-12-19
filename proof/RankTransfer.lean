import RankCharacter
import InterpBlocks

/-!
# Transport a matrix-family separator to a rank block

An embedding of the chains modulo coordinates can land in a larger space
than the original complex. For a single cycle z, its image is acted on by
a polynomial matrix T through a linear map called evaluate. The condition
only compares operators on vectors of the form evaluate T.
-/

noncomputable section
namespace HaefligerThurston.Rank
open HaefligerThurston.Interpolation
open Matrix MvPolynomial

variable {M V A Γ : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
    [Ring A] [Algebra ℝ A] {Θ : Γ → Module.End ℝ M} {χ : Γ → ℝ}

lemma WordPair.zero : WordPair Θ χ 0 0 := by
  simpa using (WordPair.scale (Θ:=Θ) (χ:=χ) (0:ℝ) WordPair.unit)

lemma WordPair.sum {ι : Type} (s : Finset ι) {f : ι → Module.End ℝ M} {c : ι → ℝ}
    (h : ∀ i ∈ s, WordPair Θ χ (f i) (c i)) :
    WordPair Θ χ (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WordPair.zero (Θ:=Θ) (χ:=χ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def simulation (Θ : Γ → Module.End ℝ M) (χ : Γ → ℝ)
    (embed : M →ₗ[ℝ] V) (evaluate : A →ₗ[ℝ] V) : Subalgebra ℝ (A × ℝ) where
  carrier := {ac | ∃ u, WordPair Θ χ u ac.2 ∧
    ∀ v T, embed v = evaluate T → embed (u v) = evaluate (ac.1 * T)}
  mul_mem' := by
    rintro ⟨a,c⟩ ⟨b,d⟩ ⟨u,hu,ha⟩ ⟨w,hw,hb⟩
    refine ⟨u*w,hu.prod hw,fun v T he => ?_⟩
    change embed (u (w v)) = evaluate (a*b*T)
    rw [mul_assoc]
    exact ha _ _ (hb _ _ he)
  add_mem' := by
    rintro ⟨a,c⟩ ⟨b,d⟩ ⟨u,hu,ha⟩ ⟨w,hw,hb⟩
    refine ⟨u+w,hu.add hw,fun v T he => ?_⟩
    change embed (u v + w v) = evaluate ((a+b)*T)
    rw [map_add,add_mul,map_add,ha v T he,hb v T he]
  algebraMap_mem' := by
    intro r
    refine ⟨r • 1,?_,fun v T he => ?_⟩
    · simpa using (WordPair.scale (Θ:=Θ) (χ:=χ) r WordPair.unit)
    · change embed (r • v) = evaluate (algebraMap ℝ A r * T)
      rw [← Algebra.smul_def, map_smul,map_smul,he]

namespace Block
variable {I P Q J n : Type} [Fintype I] [Fintype P] [Fintype Q] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
    (F : Block ℝ M I P Q)

def row_action (X : Matrix I I ℝ) (a : ℕ) : Module.End ℝ M :=
  ∑ i, ∑ j, X i j • F.theta (i,j,a)

theorem row_pair (X : Matrix I I ℝ) (a : ℕ) :
    WordPair F.theta F.chi (F.row_action X a) ((Fintype.card P : ℝ) * X.trace) := by
  have eq : ∑ i, ∑ j, X i j * F.chi (i,j,a) = (Fintype.card P : ℝ) * X.trace := by
    simp [chi, Matrix.trace, mul_ite, ← Finset.sum_mul,mul_comm]
  rw [← eq]
  exact WordPair.sum _ fun i _ => WordPair.sum _ fun j _ =>
    WordPair.scale (X i j) (WordPair.gen (i,j,a))

omit [DecidableEq J] in
lemma transfer (z : M) (g : Slots J I n)
    (sep : CanSeparate (family g) (fun X => (Fintype.card P : ℝ)*X.trace))
    (embed : M →ₗ[ℝ] V) (evaluate : Matrix n n (MvPolynomial J ℝ) →ₗ[ℝ] V)
    (initial : embed z = evaluate 1)
    (ann : ∀ v, embed v = 0 → v ∈ discarded F.C)
    (compat : ∀ X a v T, embed v = evaluate T →
      embed (F.row_action X a v) = evaluate (current (family g) X a * T)) :
    ∃ u, WordPair F.theta F.chi u 1 ∧ u z ∈ discarded F.C := by
  let S := simulation F.theta F.chi embed evaluate
  have hc : ContainsCurrents S (lifted (family g)) (fun X => (Fintype.card P : ℝ)*X.trace) :=
    fun X a => ⟨F.row_action X a, F.row_pair X a, compat X a⟩
  obtain ⟨u,hw,ha⟩ := sep S hc
  refine ⟨u,hw,ann (u z) ?_⟩
  have he := ha z 1 initial
  simpa only [zero_mul,map_zero] using he
end Block
end HaefligerThurston.Rank
