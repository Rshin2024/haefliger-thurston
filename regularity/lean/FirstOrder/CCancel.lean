import FirstOrder.Model

/-! # Cancellation of the packed endpoint differences -/

noncomputable section
namespace HTFirst.C

/-- Carry one primitive across an additive map and cancel finitely many
endpoint differences. Only the equation on that primitive is needed. -/
theorem cancel {n p k : ℕ} {I T : Type}
    (F : (X n (I × T)).A →+ (X n I).A)
    (r U : (X n (I × T)).A) (a b : Fin k → (X n (I × T)).A)
    (hU : (X n (I × T)).d U = r - ∑ c, (b c - a c))
    (hgrade : F U ∈ (X n I).grade (p + 1))
    (hcomm : (X n I).d (F U) = F ((X n (I × T)).d U))
    (heq : ∀ c, F (b c) - F (a c) ∈ (X n I).complex.bounds p) :
    F r ∈ (X n I).complex.bounds p := by
  have hsum : (∑ c, (F (b c) - F (a c))) ∈ (X n I).complex.bounds p :=
    AddSubgroup.sum_mem _ fun c _ => heq c
  have hd : (X n I).d (F U) ∈ (X n I).complex.bounds p := ⟨F U, hgrade, rfl⟩
  rw [hcomm, hU, map_sub, map_sum] at hd
  simp only [map_sub] at hd
  have h := ((X n I).complex.bounds p).add_mem hd hsum
  rwa [sub_add_cancel] at h

end HTFirst.C
