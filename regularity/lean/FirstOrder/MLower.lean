import FirstOrder.MSlots

/-! # Homology detection for the projection to auxiliary slots -/
namespace HTFirst

variable {n p : ℕ} {I T : Type} [Countable I] [Countable T]

theorem slots_lower (low : Lower n p) (j : ℕ) (hj : j < p) :
    Subsingleton ((slots n I T).Q.H j) :=
  (slots n I T).lower j (low (I × T) j hj)

/-- Detect a class by the two complementary masks on the auxiliary factor. -/
theorem slots_injective (low : Lower n p) (hp : 0 < p) :
    Function.Injective ((slots n I T).project.map p) := by
  apply (slots n I T).project_injective p
  cases p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ j =>
    have hd : (masks n (I × T)).Detect (j+1) :=
      masks_detect (fun k _ hk => low (I × T) k hk)
    intro U z hl hr
    exact hd (Prod.snd ⁻¹' U) z hl hr

theorem slots_boundary (low : Lower n p) (hp : 0 < p)
    {z : (X n (I × T)).A} (hz : z ∈ (X n (I × T)).complex.cycles p)
    (hb : (slots n I T).eval z ∈ (slots n I T).Q.bounds p) :
    z ∈ (X n (I × T)).complex.bounds p :=
  ((slots n I T).project.map_injective_iff p).mp (slots_injective low hp) z hz hb

end HTFirst
