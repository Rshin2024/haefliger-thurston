import KoszulSplit
/-! Polynomial degree and the weight-zero coefficient subspace. -/
noncomputable section
namespace HaefligerThurston.Koszul
open TensorProduct MvPolynomial
variable {R L I W : Type} [CommRing R] [AddCommGroup L] [Module R L]
   [AddCommGroup W] [Module R W]

def entry (v : E R L) (p : MvPolynomial I R) (w : W) : Complex R L I W :=
  (v ⊗ₜ[R] p) ⊗ₜ[R] w

def polyLT (R I : Type) [CommRing R] (n : ℕ) :=
  Submodule.span R {p : MvPolynomial I R | ∃ l : List I, l.length<n ∧ symbol R l = p}

lemma polyLT_mono {n m : ℕ} (e : n ≤ m) : polyLT R I n ≤ polyLT R I m := by
  apply Submodule.span_mono
  rintro _ ⟨l,h,rfl⟩
  exact ⟨l,h.trans_le e,rfl⟩

lemma polyLT_raise {p : MvPolynomial I R} {n : ℕ} (h : p ∈ polyLT R I n) (i : I) :
    X i * p ∈ polyLT R I (n+1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,e,rfl⟩ := h
    exact Submodule.subset_span ⟨i::l,by simp [e],symbol_cons i l⟩
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

lemma pderiv_symbol [DecidableEq I] (i : I) (l : List I) :
    pderiv i (symbol R l) ∈ polyLT R I l.length := by
  induction l with
  | nil =>
    have e : symbol R ([]:List I) = 1 := rfl
    rw [e,Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
  | cons j l ih =>
    rw [List.length_cons,symbol_cons,pderiv_mul]
    apply Submodule.add_mem _ _ (polyLT_raise ih _)
    by_cases e : j=i
    · subst j;rw [pderiv_X,Pi.single_eq_same,one_mul]
      exact Submodule.subset_span ⟨l,Nat.lt_succ_self _,rfl⟩
    · rw [pderiv_X_of_ne e,zero_mul];exact Submodule.zero_mem _

def degreeLT (R L I W : Type) [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup W] [Module R W] (n : ℕ) :=
  Submodule.span R {x : Complex R L I W |
     ∃ v l w, List.length l < n ∧ x = entry v (symbol R l) w}

lemma entry_mem (v : E R L) (w : W) {p : MvPolynomial I R} {n : ℕ} (hp : p ∈ polyLT R I n) :
    entry v p w ∈ degreeLT R L I W n := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,e,rfl⟩ := h
    exact Submodule.subset_span ⟨v,l,w,e,rfl⟩
  | zero => simp [entry]
  | add _ _ _ _ h k =>
    rw [entry,tmul_add,add_tmul];exact Submodule.add_mem _ h k
  | smul r _ _ h =>
    rw [entry,tmul_smul,smul_tmul'];exact Submodule.smul_mem _ _ h

lemma degree_zero : degreeLT R L I W 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro x ⟨v,l,w,h,_⟩
  exact False.elim (Nat.not_lt_zero _ h)

lemma degree_mono {n m : ℕ} (e : n ≤ m) : degreeLT R L I W n ≤ degreeLT R L I W m := by
  apply Submodule.span_mono
  rintro _ ⟨v,l,w,h,rfl⟩
  exact ⟨v,l,w,h.trans_le e,rfl⟩

end HaefligerThurston.Koszul
