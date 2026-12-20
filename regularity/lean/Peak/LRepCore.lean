import Peak.LData

/-!
# Canonical representatives of an ordered pair pattern

The representative depends only on the pattern. A pattern defining an
equivalence relation uses one element of each quotient class. An invalid
pattern uses the identity. Neither finiteness nor an inhabitant is required.
-/

noncomputable section
namespace Peak.Layer

variable {ι : Type}

private def pattern (b : ι × ι → Bool) (i j : ι) : Prop := b (i,j) = true

private def classes (b : ι × ι → Bool) (h : Equivalence (pattern b)) : Setoid ι :=
  ⟨pattern b,h⟩

open Classical in
def rep (b : ι × ι → Bool) (i : ι) : ι :=
  if h : Equivalence (pattern b) then (Quotient.mk (classes b h) i).out else i

/-- Idempotence holds even when the pattern does not define an equivalence. -/
theorem rep_idem (b : ι × ι → Bool) (a : ι) : rep b (rep b a) = rep b a := by
  by_cases h : Equivalence (pattern b)
  · simp only [rep, dite_eq_left h, Quotient.out_eq]
  · simp only [rep, dite_eq_right h]

theorem rep_of_equivalence {b : ι × ι → Bool}
    (h : Equivalence (fun i j => b (i,j) = true)) (i j : ι) :
    rep b i = rep b j ↔ b (i,j) = true := by
  change Equivalence (pattern b) at h
  simp only [rep, dite_eq_left h]
  constructor
  · intro e
    have he := congrArg (Quotient.mk (classes b h)) e
    rw [Quotient.out_eq, Quotient.out_eq] at he
    exact Quotient.exact he
  · intro e
    have he : Quotient.mk (classes b h) i = Quotient.mk (classes b h) j :=
      Quotient.sound e
    exact congrArg Quotient.out he

end Peak.Layer
