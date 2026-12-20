import Anchor
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# A direct rank reduction on chains

Let Z be the cycles and B the boundaries in one degree of a characteristic-zero
chain complex. A commuting system of Weyl pairs can be eliminated on
chains without any flatness assertion about the quotient by coordinates.
Only the commutator rule and local nilpotence of the derivatives are used.
-/

namespace HaefligerThurston.Rank
variable {𝕜 M : Type} [Field 𝕜] [CharZero 𝕜] [AddCommGroup M] [Module 𝕜 M]

def Stable (D : Module.End 𝕜 M) (B : Submodule 𝕜 M) : Prop :=
  ∀ ⦃x⦄, x ∈ B → D x ∈ B

def LocNil (D : Module.End 𝕜 M) : Prop :=
  ∀ x : M, ∃ n : ℕ, D^[n] x = 0

variable {B Z : Submodule 𝕜 M} {X D : Module.End 𝕜 M}

omit [CharZero 𝕜] in
lemma iter_in {x : M} (h : Stable D B) (hx : x ∈ B) (n : ℕ) :
    D^[n] x ∈ B := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h ih

omit [CharZero 𝕜] in
lemma last_nonzero {x : M} (hx : x ∉ B) (h : ∃ n : ℕ, D^[n] x ∈ B) :
    ∃ n : ℕ, D^[n] x ∉ B ∧ D (D^[n] x) ∈ B := by
  classical
  have h1 := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e] at h1; exact False.elim (hx h1)
  | succ n =>
    rw [e,Function.iterate_succ_apply'] at h1
    exact ⟨n, Nat.find_min h (by omega), h1⟩

omit [CharZero 𝕜] in
lemma weyl_iter (hx : ∀ v, D (X v) = X (D v) + v) (v : M) (n : ℕ) :
    D^[n+1] (X v) = X (D^[n+1] v) + (n+1) • D^[n] v := by
  induction n with
  | zero => simpa using hx v
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1) (X v), ih, map_add, hx,
        Function.iterate_succ_apply' _ (n+1) v, map_nsmul,
        ← Function.iterate_succ_apply' D n v, succ_nsmul _ (n+1)]
    abel

lemma weyl_drop (hx : ∀ v, D (X v) = X (D v) + v)
    (hd : Stable D B) (hm : Stable X B) (hn : LocNil D)
    (v : M) (hv : D (X v) ∈ B) : v ∈ B := by
  by_contra h
  obtain ⟨n, hn⟩ := hn v
  obtain ⟨j, hj, hj'⟩ := last_nonzero (D := D) h ⟨n, hn.symm ▸ B.zero_mem⟩
  have hdv : D^[j+1] (X v) ∈ B := by
    rw [Function.iterate_succ_apply]
    exact iter_in hd hv _
  rw [weyl_iter hx, Function.iterate_succ_apply', B.add_mem_iff_right (hm hj')] at hdv
  have hh : ((j+1 : ℕ) : 𝕜) • D^[j] v ∈ B := by
    simpa only [Nat.cast_smul_eq_nsmul] using hdv
  exact hj ((B.smul_mem_iff (by exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : ((j+1 : ℕ) : 𝕜) ≠ 0)).mp hh)

theorem survive_one (hx : ∀ v, D (X v) = X (D v) + v)
    (hd : Stable D B) (hm : Stable X B) (hn : LocNil D) (hz : Stable D Z)
    (prev : ∃ z ∈ Z, z ∉ B) : ∃ z ∈ Z, z ∉ B ⊔ LinearMap.range X := by
  obtain ⟨z,hz',h⟩ := prev
  obtain ⟨n, he⟩ := hn z
  obtain ⟨j,hj,hj'⟩ := last_nonzero (D := D) h ⟨n, he.symm ▸ B.zero_mem⟩
  refine ⟨D^[j] z, iter_in hz hz' j, ?_⟩
  intro hmem
  rcases Submodule.mem_sup.mp hmem with ⟨u,hu,_,⟨v,rfl⟩,eq⟩
  rw [← eq, map_add, B.add_mem_iff_right (hd hu)] at hj'
  exact hj (eq ▸ B.add_mem hu (hm (weyl_drop hx hd hm hn v hj')))

variable {I : Type}

def cut (B : Submodule 𝕜 M) (X : I → Module.End 𝕜 M) (s : Finset I) :
    Submodule 𝕜 M := B ⊔ s.sup (fun i => LinearMap.range (X i))

omit [CharZero 𝕜] in
lemma cut_insert [DecidableEq I] (B : Submodule 𝕜 M) (X : I → Module.End 𝕜 M)
    (s : Finset I) (i : I) :
    cut B X (insert i s) = cut B X s ⊔ LinearMap.range (X i) := by
  simp only [cut, Finset.sup_insert, sup_assoc, sup_comm (LinearMap.range (X i))]

omit [CharZero 𝕜] in
lemma stable_cut {X : I → Module.End 𝕜 M} (h : Stable D B) (s : Finset I)
    (hcomm : ∀ i ∈ s, ∀ v, D (X i v) = X i (D v)) : Stable D (cut B X s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cut] using h
  | @insert i s _ ih =>
    have hh := ih fun j hj => hcomm j (Finset.mem_insert_of_mem hj)
    rw [cut_insert]
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨u,hu,_,⟨v,rfl⟩,rfl⟩
    rw [map_add, hcomm i (Finset.mem_insert_self ..)]
    exact Submodule.mem_sup.mpr ⟨_,hh hu,_,⟨D v,rfl⟩,rfl⟩

/-- In one chain degree some original cycle survives modulo boundaries and
the images of *all* the chosen coordinate multiplications. -/
theorem survive (B Z : Submodule 𝕜 M) (X D : I → Module.End 𝕜 M)
    (weyl : ∀ i v, D i (X i v) = X i (D i v) + v)
    (commX : ∀ i j v, X i (X j v) = X j (X i v))
    (commD : ∀ i j, i ≠ j → ∀ v, D i (X j v) = X j (D i v))
    (bx : ∀ i, Stable (X i) B) (bd : ∀ i, Stable (D i) B)
    (zd : ∀ i, Stable (D i) Z) (nil : ∀ i, LocNil (D i))
    (z : ∃ v ∈ Z, v ∉ B) (s : Finset I) : ∃ v ∈ Z, v ∉ cut B X s := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cut] using z
  | @insert i s hi ih =>
    rw [cut_insert]
    exact survive_one (weyl i)
      (stable_cut (bd i) s (fun j hj => commD i j (fun h => hi (h ▸ hj))))
      (stable_cut (bx i) s (fun j _ => commX i j)) (nil i) (zd i) ih

end HaefligerThurston.Rank
