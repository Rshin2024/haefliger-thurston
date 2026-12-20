import FiniteDirect.Order
import FiniteDirect.GermFiber
import FiniteCritical.HurSphereGlue

/-!
# Coordinates for the simplex boundary inside a higher-dimensional space

Append zero to the first i+1 coordinates. Subtracting the minimum
produces a nonnegative tuple with a zero entry. Its positive-mass locus
is open and is precisely the complement of the skipped coordinate plane.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.Points
open FiniteGerms Hur

namespace Coordinates
variable {i n : ℕ} (hi : i < n)

def raw (z : Model n) : Fin (i+2) → ℝ :=
  Fin.snoc (α:=fun _ => ℝ) (fun j : Fin (i+1) => z (Fin.castLE hi j)) 0

omit [FiniteDirect.Regularity] in
lemma first (z : Model n) (j : Fin (i+1)) :
    raw hi z j.castSucc = z (Fin.castLE hi j) := Fin.snoc_castSucc _ _ _

omit [FiniteDirect.Regularity] in
lemma end_zero (z : Model n) : raw hi z (Fin.last (i+1)) = 0 := Fin.snoc_last _ _

omit [FiniteDirect.Regularity] in
lemma raw_cont (j : Fin (i+2)) : Continuous (fun z => raw hi z j) := by
  cases j using Fin.lastCases with
  | last => simp only [end_zero];exact continuous_const
  | cast j => simp only [first];exact (EuclideanSpace.proj _).continuous

def minimum (z : Model n) := Finset.univ.inf' Finset.univ_nonempty (raw hi z)

omit [FiniteDirect.Regularity] in
lemma minimum_cont : Continuous (minimum hi) :=
  Continuous.finset_inf'_apply (f:=fun j z => raw hi z j) Finset.univ_nonempty
    (fun j _ => raw_cont hi j)

def lifted (z : Model n) (j : Fin (i+2)) := raw hi z j - minimum hi z

omit [FiniteDirect.Regularity] in
lemma lifted_nonneg (z : Model n) (j : Fin (i+2)) : 0 ≤ lifted hi z j :=
  sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ j))

omit [FiniteDirect.Regularity] in
lemma lifted_cont (j : Fin (i+2)) : Continuous (fun z => lifted hi z j) :=
  (raw_cont hi j).sub (minimum_cont hi)

omit [FiniteDirect.Regularity] in
lemma vanishes (z : Model n) : ∃ j, lifted hi z j = 0 := by
  obtain ⟨j,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (raw hi z)
  exact ⟨j,sub_eq_zero.mpr e.symm⟩

def mass (z : Model n) := ∑ j, lifted hi z j

omit [FiniteDirect.Regularity] in
lemma mass_cont : Continuous (mass hi) :=
  continuous_finsetSum _ (fun j _ => lifted_cont hi j)

def region : Set (Model n) := {z | 0 < mass hi z}

omit [FiniteDirect.Regularity] in
lemma region_open : IsOpen (region hi) := isOpen_lt continuous_const (mass_cont hi)

omit [FiniteDirect.Regularity] in
lemma region_iff (z : Model n) : z ∈ region hi ↔ ∃ j : Fin (i+1), z (Fin.castLE hi j) ≠ 0 := by
  constructor
  · intro h
    by_contra! e
    have q (j : Fin (i+2)) : raw hi z j = 0 := by
      cases j using Fin.lastCases with
      | last => exact end_zero _ _
      | cast j => exact (first hi z j).trans (e j)
    obtain ⟨j,hj⟩ := vanishes hi z
    have a := sub_eq_zero.mp hj
    have b : minimum hi z = 0 := a.symm.trans (q j)
    exact h.ne' (Finset.sum_eq_zero fun k _ => sub_eq_zero.mpr ((q k).trans b.symm))
  rintro ⟨j,h⟩
  have v : ∃ l, 0 < lifted hi z l := by
    by_contra! e
    have a (k) : raw hi z k = minimum hi z :=
      sub_eq_zero.mp (le_antisymm (e k) (lifted_nonneg hi z k))
    exact h ((first hi z j).symm.trans ((a _).trans ((a _).symm.trans (end_zero hi z))))
  obtain ⟨l,hl⟩ := v
  exact hl.trans_le (Finset.single_le_sum (fun k _ => lifted_nonneg hi z k) (Finset.mem_univ l))

end Coordinates
end FiniteOrderTools.Points
