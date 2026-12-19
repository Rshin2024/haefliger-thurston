import PlaceRelabelSplit
import ThinPlotRemove

/-!
# Reduction of arbitrary weighted index sets to the natural numbers

Properness gives a concrete injection into the natural numbers.
The exact weight extends across this injection. Unused indices
carry the elementary weight j + 1.
-/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
open Assembly.Rates

def count (a : Weight I) : I ↪ ℕ where
  toFun := Numbering.code (fun _ => ()) a.val ∅
  inj' := by
    intro i j h
    by_contra e
    have s := Numbering.separated a.proper (s:=fun _ => ()) (Z:=∅) (by simp) rfl e
    omega

def continued (a : Weight I) (f : I ↪ ℕ) : Weight ℕ where
  val := Function.extend f a.val (fun i => (i:ℝ)+1)
  positive i := by
    by_cases h : i∈range f
    · obtain ⟨j,rfl⟩ := h
      rw [f.injective.extend_apply];exact a.positive _
    rw [Function.extend_apply' _ _ _ h]
    positivity
  proper t := by
    apply (((a.proper t).image f).union (finite_Iic ⌊t⌋₊)).subset
    intro i hi
    change Function.extend f a.val (fun i => (i:ℝ)+1) i ≤ t at hi
    by_cases h : i∈range f
    · obtain ⟨j,rfl⟩ := h
      rw [f.injective.extend_apply] at hi
      exact .inl ⟨j,hi,rfl⟩
    rw [Function.extend_apply' _ _ _ h] at hi
    exact .inr (Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans hi))

lemma continued_at (a : Weight I) (f : I ↪ ℕ) (i : I) : (continued a f).val (f i)=a.val i :=
  f.injective.extend_apply a.val (fun i => (i:ℝ)+1) i

def relabel (a : Weight I) (f : I ↪ ℕ) : Relabel a (continued a f) where
  slot := f
  bound := ⟨1,zero_lt_one,fun i => by rw [continued_at,one_mul]⟩

lemma numbering (a : Weight I) : ∃ b : Weight ℕ, ∃ f : Relabel a b,
    ∀ i, b.val (f.slot i)=a.val i :=
  ⟨continued a (count a), relabel a (count a), continued_at _ _⟩

def shift (N : ℕ) : ℕ ↪ ℕ := ⟨fun i => i+N,fun _ _ e => Nat.add_right_cancel e⟩
def tail (a : Weight ℕ) (N : ℕ) : Weight ℕ := a.pull (shift N) (shift N).injective.tendsto_cofinite

def includeTail (a : Weight ℕ) (N : ℕ) : Relabel (tail a N) a where
  slot := shift N
  bound := ⟨1,zero_lt_one,fun _ => (one_mul _).symm.le⟩

lemma tail_at (a : Weight ℕ) (N i : ℕ) : (tail a N).val i=a.val (i+N) := rfl

end HaefligerThurston.Paths.Array
