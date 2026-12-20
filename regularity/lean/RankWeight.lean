import RankSlice

/-!
# Maximal rank forces the indicated positive trace character

D and X are the slice derivatives and coordinates. Y denotes the remaining
lower block. Operators act on the left in Lean, so composition of operators
is in the reverse order to right Weyl multiplication.
-/

namespace HaefligerThurston.Rank
variable {𝕜 M I P Q : Type} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]

lemma joint_kernel {K Z : Submodule 𝕜 M} (Y : I → Module.End 𝕜 M)
    (comm : ∀ i j v, Y i (Y j v) = Y j (Y i v))
    (keep : ∀ i, Stable (Y i) K) (cyc : ∀ i, Stable (Y i) Z)
    (nil : ∀ i v, v ∈ Z → ∃ n : ℕ, (Y i)^[n] v ∈ K)
    (surv : ∃ z ∈ Z, z ∉ K) (s : Finset I) :
    ∃ z ∈ Z, z ∉ K ∧ ∀ i ∈ s, Y i z ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases surv with ⟨z,hz,h⟩
    exact ⟨z,hz,h,by simp⟩
  | @insert i s _ ih =>
    rcases ih with ⟨z,hz,h,hit⟩
    obtain ⟨j,hj,hj'⟩ := last_nonzero h (nil i z hz)
    refine ⟨_,iter_in (cyc i) hz j,hj,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hj'
    · have hc : Function.Commute (Y k) (Y i) := comm k i
      rw [hc.iterate_right j z]
      exact iter_in (keep i) (hit k hk) _

def discarded [Fintype I] [Fintype P] (X : I → P → Module.End 𝕜 M) :=
  Finset.univ.sup fun t : I × P => LinearMap.range (X t.1 t.2)

lemma coord_discarded [Fintype I] [Fintype P] (X : I → P → Module.End 𝕜 M)
    (i : I) (b : P) (v : M) : X i b v ∈ discarded X := by
  have incl : LinearMap.range (X i b) ≤ discarded X :=
    Finset.le_sup (f := fun t : I × P => LinearMap.range (X t.1 t.2)) (Finset.mem_univ (i,b))
  exact incl ⟨v,rfl⟩

/-- An arbitrary operator preserving B and sending every killed
coordinate image into B plus the killed coordinates preserves the sum. -/
lemma preserve_sum (B : Submodule 𝕜 M) (X : I → Module.End 𝕜 M)
    (D : Module.End 𝕜 M) (s : Finset I) (h : Stable D B)
    (k : ∀ i ∈ s, ∀ v, D (X i v) ∈ cut B X s) : Stable D (cut B X s) := by
  have incl : cut B X s ≤ (cut B X s).comap D := by
    refine sup_le (fun v hv => Submodule.mem_sup_left (h hv)) (Finset.sup_le ?_)
    intro i hi
    rintro _ ⟨v,rfl⟩
    exact k i hi v
  exact fun _ hv => incl hv

variable [Fintype I] [Fintype P] [Fintype Q] [DecidableEq I]

/-- C is the lower block in the pivot columns, L its right derivative.
R is the right derivative on the nonpivot columns. K is the sum of the
boundary subspace and the images of multiplication by entries of C. -/
lemma trace_character (B : Submodule 𝕜 M)
    (C L : I → P → Module.End 𝕜 M) (Y R : I → Q → Module.End 𝕜 M)
    (Θ : I → I → ℕ → Module.End 𝕜 M) (z : M)
    (weyl : ∀ i j b v, L j b (C i b v) = C i b (L j b v) - if i = j then v else 0)
    (stable : ∀ j b, Stable (R j b) (B ⊔ discarded C))
    (kills : ∀ i b, Y i b z ∈ B ⊔ discarded C)
    (cartan : ∀ i j a, Θ i j a z + ((∑ b, L j b (C i b z)) +
         (∑ b, R j b (Y i b z))) ∈ B) (i j : I) (a : ℕ) :
    Θ i j a z - (if i = j then (Fintype.card P : 𝕜) else 0) • z ∈ B ⊔ discarded C := by
  let K := B ⊔ discarded C
  have h₀ : Θ i j a z + ((∑ b, L j b (C i b z)) + (∑ b, R j b (Y i b z))) ∈ K :=
    Submodule.mem_sup_left (cartan i j a)
  have h₁ : ∑ b, R j b (Y i b z) ∈ K := K.sum_mem fun b _ => stable j b (kills i b)
  have h₂ : ∑ b, C i b (L j b z) ∈ K := K.sum_mem fun b _ =>
    Submodule.mem_sup_right (coord_discarded _ _ _ _)
  rw [← add_assoc, K.add_mem_iff_left h₁] at h₀
  simp_rw [weyl i j] at h₀
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← add_sub_assoc,
     add_sub_right_comm, K.add_mem_iff_left h₂] at h₀
  by_cases e : i=j
  · simpa only [e, ite_true, Nat.cast_smul_eq_nsmul] using h₀
  · simpa [e] using h₀

end HaefligerThurston.Rank
