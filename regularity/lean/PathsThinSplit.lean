import PathsThinBlocks

/-!
# Splitting any nonzero narrow coordinate space

No nonzero assumption is made on the passive factor or on the
remaining narrow coordinates after removing one real axis.
-/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
open Module

abbrev Rest (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  Fin (finrank ℝ D-1) → ℝ

def split (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Nontrivial D] : D ≃L[ℝ] ℝ × Rest D :=
  ContinuousLinearEquiv.ofFinrankEq (by
    have pos := finrank_pos_iff (R:=ℝ) (M:=D) |>.mpr ‹Nontrivial D›
    unfold Rest
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    omega)

lemma split_rank (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial D] :
    finrank ℝ ((ℝ × Rest D) × P)=finrank ℝ (D × P) :=
  ((split D).prodCongr (ContinuousLinearEquiv.refl ℝ P)).toLinearEquiv.finrank_eq.symm

lemma transport [Nontrivial D] (a : Weight I)
    (h : ∀ b : Weight ℕ, Subsingleton ((family b (ℝ × Rest D) P).complex.H n)) :
    Subsingleton ((family a D P).complex.H n) :=
  transfer (split D) (ContinuousLinearEquiv.refl ℝ P) (of_nat a h)

lemma lower_transport [Nontrivial D] (a : Weight I)
    (h : ∀ b : Weight ℕ, Lower b (ℝ × Rest D) P n) :
    Lower a D P n :=
  lower_transfer (split D) (ContinuousLinearEquiv.refl ℝ P) (lower_of_nat a h)

def SplitRange (p : ℕ) : Prop :=
  ∀ (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P], p≤finrank ℝ ((ℝ × D) × P) →
    ∀ a : Weight ℕ, Subsingleton ((family a (ℝ × D) P).complex.H p)

def Range (p : ℕ) : Prop :=
  ∀ (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial D], p≤finrank ℝ (D × P) →
    ∀ {U : Type} (a : Weight U), Subsingleton ((family a D P).complex.H p)

theorem full (h : SplitRange p) : Range p := by
  intro D P _ _ _ _ _ _ _ l U a
  exact transport a (h _ _ (by rwa [split_rank]))

theorem range_lower [Nontrivial D] (h : ∀ k, 0<k → k<p → Range k)
    (a : Weight I) (d : p≤finrank ℝ (D × P)) : Lower a D P p := by
  rintro (_|k) hk hn
  · exact False.elim (Nat.lt_irrefl _ hk)
  exact (family_iff a D P k).mpr (h _ hk hn D P (hn.le.trans d) a)

end HaefligerThurston.Paths.Array
