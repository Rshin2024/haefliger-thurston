import PlaceDirect

/-!
# Equality of direct placement homomorphisms under address changes

The source is the integral homology of projected families of smooth
simplicial chains. Both endpoints are the direct, single-copy packings.
The first nontrivial degree needs no homological input.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Filter
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
    {A : Weight (All I)} {L D : S → ℝ} {R : Phases a} {h : Schedule a A.val L D}
    {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : ℕ} {b : Weight S} {w : Witness b}

lemma ordinary_value (o : S) (low : Lower A ℝ (F × P) (p+1)) :
    (oneRow h o).value R low = (ordinaryPacking (direct_suitable h R) o low).value :=
  direct_value _ _ (ordinaryReader _ _) (fun hk σ => direct_plot hk σ o) _

lemma simultaneous_value (e : w.val = L) (hd : Assembly.Rates.Dominates D L)
    (low : Lower A ℝ (F × P) (p+1)) :
    (rows h e hd).value R low = (simultaneousPacking (direct_suitable h R) e low).value := by
  apply direct_value _ _ (simultaneousReader _ _)
  intro K n hk σ
  apply Simplex.ext
  intro i
  apply Plot.ext
  intro t
  exact congrArg (fun z => linearChange (regroup F P) (Plot.val z t)) (direct_plot hk σ i)

abbrev old (a : ∀ s, Addresses (I s)) : Phases a := fun s => (a s).enter
abbrev new (a : ∀ s, Addresses (I s)) : Phases a := fun s => (a s).leave

theorem ordinary_address (h : Schedule a A.val L D) (o : S)
    (low : Lower A ℝ (F × P) (p+1))
    (hc : ∀ R : Phases a, Lower (copyWeight h R) ℝ (F × P) (p+1)) :
    (ordinaryPacking (direct_suitable h (old a)) o low).value =
      (ordinaryPacking (direct_suitable h (new a)) o low).value := by
  rw [← ordinary_value,← ordinary_value]
  exact (oneRow h o).address_invariance low hc

theorem simultaneous_address (h : Schedule a A.val L D)
    (e : w.val = L) (hd : Assembly.Rates.Dominates D L)
    (low : Lower A ℝ (F × P) (p+1))
    (hc : ∀ R : Phases a, Lower (copyWeight h R) ℝ (F × P) (p+1)) :
    (simultaneousPacking (direct_suitable h (old a)) e low).value =
      (simultaneousPacking (direct_suitable h (new a)) e low).value := by
  rw [← simultaneous_value e hd,← simultaneous_value e hd]
  exact (rows h e hd).address_invariance low hc

theorem lower_two {J : Type} (a : Weight J) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Lower a ℝ (F × P) 2 := by
  intro n hn hp
  rw [show n = 1 by omega]
  exact ThinArray.homology_one _ _ _

theorem ordinary_address_two (h : Schedule a A.val L D) (o : S) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    (ordinaryPacking (direct_suitable h (old a)) o (lower_two A F P)).value =
      (ordinaryPacking (direct_suitable h (new a)) o (lower_two A F P)).value :=
  ordinary_address h o _ (fun _ => lower_two _ _ _)

theorem simultaneous_address_two (h : Schedule a A.val L D)
    (e : w.val = L) (hd : Assembly.Rates.Dominates D L) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    (simultaneousPacking (direct_suitable h (old a)) e (lower_two A F P)).value =
      (simultaneousPacking (direct_suitable h (new a)) e (lower_two A F P)).value :=
  simultaneous_address h e hd _ (fun _ => lower_two _ _ _)

end HaefligerThurston.Placement.Linear
