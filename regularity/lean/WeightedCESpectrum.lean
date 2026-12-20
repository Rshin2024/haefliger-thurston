import WeightedCEBasisRows

/-!
# The scalar-ring generator test on an external tensor module

Each spectrum piece carries a tuple of slot weights. For a Weyl
coefficient or derivative, the tuple is unchanged. Multiplication
by τ_i or its inverse adds or subtracts b in slot i. The boundedness
test then propagates to the generated ring without commutativity.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

variable {R : Type} [Ring R] {T : ℤ → Type}
    [∀ b, AddCommGroup (T b)] [∀ b, Module Rᵐᵒᵖ (T b)] [∀ b, Module ℚ (T b)]
    {ι : Type}

abbrev Spectrum (T : ℤ → Type) [∀ b, AddCommGroup (T b)] [∀ b, Module ℚ (T b)] (ι : Type) :=
  ∀ b, (ι → ℤ) → Submodule ℚ (T b)

namespace Spectrum

variable (R) (Y : Spectrum T ι)

/-- At least one slot carries the distinguished excess w. -/
def tracks : Tracks R T where
  Y b r w := Submodule.span ℚ {y | ∃ x : ι → ℤ, (∀ i, r ≤ x i) ∧ (∃ i, r+w ≤ x i) ∧ y ∈ Y b x}
  mono := by
    intro b w r s hrs
    apply Submodule.span_le.mpr
    rintro y ⟨x,hx,⟨j,hj⟩,hy⟩
    exact Submodule.subset_span ⟨x,fun i => hrs.trans (hx i),⟨j,by omega⟩,hy⟩

variable {R} {Y} {c : R}

def Shifts (Y : Spectrum T ι) (c : R) (s : ι → ℤ) :=
  ∀ b : ℤ, 1 ≤ b → ∀ x : ι → ℤ, ∀ y ∈ Y b x,
    MulOpposite.op c • y ∈ Y b (fun i => x i + b*s i)

lemma of_shift {s : ι → ℤ} {k : ℤ} (hs : ∀ i, -k ≤ s i) (e : Shifts Y c s) :
    (tracks R Y).Cost c k := by
  intro b hb r hr w hw y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,⟨j,hj⟩,hy⟩ := hy
    have h (i : ι) : -(k*b) ≤ b*s i := by
      have h0 := mul_le_mul_of_nonneg_left (hs i) (by omega : 0 ≤ b)
      rwa [mul_neg,mul_comm b k] at h0
    refine Submodule.subset_span ⟨_,?_,?_,e b hb x y hy⟩
    · intro i; have := hx i; have := h i; omega
    · exact ⟨j,by have := h j; omega⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [smul_add]; exact Submodule.add_mem _ h1 h2
  | smul q x _ ih =>
    have e : MulOpposite.op c • q • x = q • (MulOpposite.op c • x) := by
      let g : T b →+ T b := ⟨⟨fun x => MulOpposite.op c • x,smul_zero _⟩,smul_add _⟩
      exact g.toRatLinearMap.map_smul q x
    rw [e]; exact Submodule.smul_mem _ _ ih

lemma unshifted (e : Shifts Y c (fun _ => 0)) : (tracks R Y).Bounded c :=
  ⟨0,le_rfl,of_shift (by intro; simp) e⟩

lemma one_slot [DecidableEq ι] (j : ι) (v : ℤ) (hv : -1 ≤ v)
    (e : Shifts Y c (fun i => if i = j then v else 0)) : (tracks R Y).Bounded c :=
  ⟨1,by decide,of_shift (by intro i; split <;> omega) e⟩

def generators [DecidableEq ι] (R : Type) [Ring R] [∀ b, Module Rᵐᵒᵖ (T b)]
    (Y : Spectrum T ι) : Set R :=
  {c | Shifts Y c (fun _ => 0) ∨ ∃ j, ∃ v : ℤ, (v = 1 ∨ v = -1) ∧
    Shifts Y c (fun i => if i = j then v else 0)}

lemma basic_cost [DecidableEq ι] (h : c ∈ generators R Y) : (tracks R Y).Bounded c := by
  rcases h with h|⟨j,v,hv,h⟩
  · exact unshifted h
  · exact one_slot j v (by omega) h

theorem all_costs [DecidableEq ι] (gen : Subring.closure (generators R Y) = ⊤) :
    ∀ c : R, (tracks R Y).Bounded c :=
  (tracks R Y).of_generators _ gen (fun _ h => basic_cost h)

end Spectrum
end
end HaefligerThurston.WeightedCE
