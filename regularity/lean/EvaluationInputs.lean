import EvaluationSound
/-!
# Returning to actual nearby compactly supported smooth diffeomorphisms

A pair of diffeomorphisms defines a point of the uniform evaluation
space by dividing the two displacements by t^4. The actual two input
maps and actual composition are recovered exactly.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Slots
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : ℝ}

structure Input (ι : Type) [Fintype ι] where
  perm : Equiv.Perm (Space ι)
  forward : ContDiff ℝ ∞ perm
  backward : ContDiff ℝ ∞ perm.symm
  inside : ∀ x, 1 < dist x 0 → perm x = x

def Input.shift (g : Input ι) (i : ι) : Fun ι :=
  Map.coord ⟨g.perm,g.forward⟩ i - (Smooth.chart ι).coord i

lemma Input.shift_value (g : Input ι) (i : ι) (x : Space ι) :
    value x (g.shift i) = g.perm x i - x i := rfl

def Size (m : ℕ) (B : ℝ) (g : Input ι) := ∀ i, All 1 m 0 B (g.shift i)

abbrev Two (ι : Type) := Bool × ι
def pairField (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) : Vec ι (Two ι) :=
  fun i => input ι (b,i)

lemma pair_inside (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) :
    ∀ i, pairField ι b i ∈ region ι (Two ι) 0 := fun i => input_inside ι (b,i)

def sample (g : Bool → Input ι) (t β : Width.Param) : Data ι (Two ι) where
  t := t
  β := β
  v p := K ι (t.val^4)⁻¹ * (g p.1).shift p.2
  inside := by
    intro p x hx
    rw [map_mul, Input.shift_value, (g p.1).inside _ hx, sub_self, mul_zero]

theorem sample_recovers (g : Bool → Input ι) (t β : Width.Param) (b : Bool) (x : Space ι) :
    points (translate 4 (pairField ι b)) (sample g t β) x = (g b).perm x := by
  ext i
  unfold points
  rw [translate_value,PiLp.add_apply,PiLp.smul_apply,vector_value]
  change x i + t.val^4 * value x (K ι (t.val^4)⁻¹ * (g b).shift i) = _
  rw [map_mul, value_K, Input.shift_value, mul_inv_cancel_left₀ (pow_pos t.property.1 4).ne']
  ring

theorem sample_product (g : Bool → Input ι) (t β : Width.Param) (x : Space ι) :
    points (translate 4 (product (pairField ι false) (pairField ι true) (pair_inside ι false)))
      (sample g t β) x = (g false).perm ((g true).perm x) := by
  rw [product_value,sample_recovers,sample_recovers]

lemma sample_size {g : Bool → Input ι} (t β : Width.Param) (h : ∀ b, Size m B (g b)) :
    High (sample g t β) 1 m 0 ((t.val^4)⁻¹ * B) := by
  intro j x
  have e := (h j.1 j.2 x).scale (t.val^4)⁻¹
  rw [abs_of_pos (inv_pos.mpr (pow_pos t.property.1 4))] at e
  exact e

lemma sample_low {g : Bool → Input ι} (t β : Width.Param)
    (h : ∀ b, Size m (t.val^4) (g b)) : Low (sample g t β) m := by
  have e := sample_size t β h
  rw [inv_mul_cancel₀ (pow_pos t.property.1 4).ne'] at e
  exact e

theorem actual_estimates {I : Type} [Fintype I] {k : I → ℕ}
    {G F : I → Maps ι (Two ι)} (h : ∀ j, Error (k j) (G j) (F j)) :
    ∃ L A : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, ∃ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : Bool → Input ι) (t β : Width.Param),
      t.val * β.val⁻¹^A ≤ δ → (∀ b, Size L (t.val^4) (g b)) →
      (∀ M : ℝ, 0 ≤ M → (∀ b, Size (r+L) M (g b)) →
        ∀ j, Difference (G j (sample g t β)) (F j (sample g t β)) r
          (t.val^(k j) * (C * β.val⁻¹^a * (1+(t.val^4)⁻¹*M)))) ∧
      ((∀ b, Size (r+L) (t.val^4) (g b)) →
        ∀ j, Difference (G j (sample g t β)) (F j (sample g t β)) r
          (t.val^(k j) * (C * β.val⁻¹^a))) := by
  obtain ⟨L,A,d,hd,q⟩ := finite_estimates h
  refine ⟨L,A,d,hd,fun r => ?_⟩
  obtain ⟨a,C,hC,e⟩ := q r
  refine ⟨a,C,hC,fun g t β ht hl => ?_⟩
  have low := sample_low t β hl
  constructor
  · intro M hM hHigh
    have hn := mul_nonneg (inv_pos.mpr (pow_pos t.property.1 4)).le hM
    have h₁ := sample_size t β hHigh
    exact e (sample g t β) _ (le_add_of_nonneg_right hn) ht low
      (fun j x => (h₁ j x).enlarge zero_le_one (le_add_of_nonneg_left zero_le_one))
  · intro hh j
    have he := e (sample g t β) 1 le_rfl ht low (sample_low t β hh) j
    rw [mul_one] at he
    exact he

end HaefligerThurston.Evaluation
