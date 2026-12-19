import InterpBasis

/-!
The interpolation grid detects moving assignments that permute the columns.
The product over ordered pairs is invariant under reindexing both positions.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial

/-- The labels on a single row determine the permutation. -/
theorem assigned_injective {J : Type} {L : ℕ} (hL : 0 < L) :
    Function.Injective (assigned (J := J) (L := L)) := by
  intro σ τ h
  exact Equiv.ext fun j => Option.some.inj (congrFun h (⟨0, hL⟩, j))

variable (k : Type) [Field k] {J : Type} [Fintype J] [DecidableEq J] {L : ℕ}

/-- If no permutation describes an assignment, a gate or a cross factor vanishes. -/
theorem assignment_zero (hL : 0 < L) (a : Fin L × J → Option J)
    (ha : ∀ σ : Equiv.Perm J, a ≠ assigned σ) :
    gate (point k ∘ a) * cross (point k ∘ a) = 0 := by
  by_contra h
  have moving (p : Fin L × J) : ∃ j, a p = some j := by
    apply Option.ne_none_iff_exists'.mp
    intro hp
    apply left_ne_zero_of_mul h
    unfold gate
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simp [hp, point]
  have separate (p q : Fin L × J) (hpq : a p = a q) : p.2 = q.2 := by
    by_contra hne
    apply right_ne_zero_of_mul h
    unfold cross
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    simp [hne, hpq]
  -- One row uses all labels because the columns have distinct labels.
  let r : Fin L := ⟨0, hL⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun j : J => moving (r, j))
  have hinj : Function.Injective f := by
    intro i j hij
    apply separate (r, i) (r, j)
    rw [hf, hf, hij]
  have hsurj := Finite.surjective_of_injective hinj
  apply ha (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  funext p
  obtain ⟨j, hj⟩ := moving p
  obtain ⟨i, rfl⟩ := hsurj j
  have hcol : p.2 = i := separate p (r, i) (hj.trans (hf i).symm)
  change a p = some (f p.2)
  rw [hcol, hj]

/-- Every surviving assignment gives the same polynomial, including its sign. -/
theorem assignment_delta (σ : Equiv.Perm J) :
    gate (point k ∘ assigned (L := L) σ) * cross (point k ∘ assigned (L := L) σ) =
      delta k J L := by
  let e := (Equiv.refl (Fin L)).prodCongr σ
  unfold delta gate cross
  apply congrArg₂ (· * ·)
  · exact Fintype.prod_equiv e _ _ fun _ => rfl
  · apply Fintype.prod_equiv e
    intro p
    apply Fintype.prod_equiv e
    intro q
    simp [e, assigned, point, σ.apply_eq_iff_eq]

/-- The common grid value is invariant under all variable permutations. -/
theorem delta_symmetric (J : Type) [Fintype J] [DecidableEq J] (L : ℕ)
    (σ : Equiv.Perm J) : MvPolynomial.rename σ (delta k J L) = delta k J L := by
  calc
    _ = gate (point k ∘ assigned (L := L) σ) * cross (point k ∘ assigned (L := L) σ) := by
      simp only [delta, gate, cross, map_mul, map_prod, apply_ite, map_one, map_sub,
        rename_X, Function.comp_apply, assigned, point]
    _ = _ := assignment_delta k σ

end HaefligerThurston.Interpolation
