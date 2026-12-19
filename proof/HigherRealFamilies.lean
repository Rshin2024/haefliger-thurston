import HigherRealScalar

/-!
# Separators on concrete arrays, with no bound on polynomial degrees

The labels are the surviving lower coordinate columns, the moving field
columns, any finite list of anchor duals, and one dual label per moving
field. A label can occur repeatedly or not at all. The number of tensor
positions is independent of the number of labels.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Matrix Module MvPolynomial HaefligerThurston.Rank HaefligerThurston.Interpolation

variable {B U T D A : Type}

/-- Two kinds of standard columns followed by two kinds of dual columns. -/
abbrev Label (B U T : Type) := (B ⊕ U) ⊕ (T ⊕ U)

def profile (col : A → Label B U T) : Profile A (Label B U T) U where
  col := col
  std := fun l => l.isLeft
  owner := fun l => match l with
    | .inl (.inl _) | .inr (.inl _) => none
    | .inl (.inr j) | .inr (.inr j) => some j

variable [Fintype B] [Fintype U] [Fintype T] [Fintype D] [DecidableEq U]

lemma narrow (col : A → Label B U T)
    (h : Fintype.card B + Fintype.card U < Fintype.card D) :
    (profile col).Narrow D := by
  classical
  constructor
  · have hs : (Finset.univ.filter fun l => (profile col).std l = true) ⊆
        (Finset.univ : Finset (B ⊕ U)).image Sum.inl := by
      rintro (a|a) ha
      · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
      · exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp ha).2)
    exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans_lt (by simpa using h)
  · have hs : (Finset.univ.filter fun l =>
        (profile col).std l = false ∧ (profile col).owner l ≠ none) ⊆
        (Finset.univ : Finset U).image (fun j => Sum.inr (Sum.inr j)) := by
      rintro (a|a) ha
      · simp [profile] at ha
      · cases a with
        | inl t => simp [profile] at ha
        | inr j => exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans_lt (by
      rw [Finset.card_univ];omega)

section Character
variable {M Γ n S : Type} [AddCommGroup M] [Module ℝ M] [CommRing S] [Algebra ℝ S]
    [Fintype n] [DecidableEq n] (Θ : Γ → End ℝ M) (χ : Γ → ℝ) (f : M →ₗ[ℝ] (n → S))
    (z : U → S)

/-- Polynomial matrix identities interpreted simultaneously on every input. -/
def interpreted : Subalgebra ℝ (Matrix n n (MvPolynomial U ℝ) × ℝ) where
  carrier := {a | ∃ u, WordPair Θ χ u a.2 ∧
    ∀ v, f (u v) = (aeval z).mapMatrix a.1 *ᵥ f v}
  mul_mem' := by
    rintro ⟨a,c⟩ ⟨b,d⟩ ⟨u,hu,ha⟩ ⟨w,hw,hb⟩
    refine ⟨u*w,hu.prod hw,fun v => ?_⟩
    change f (u (w v)) = (aeval z).mapMatrix (a*b) *ᵥ f v
    rw [ha,hb,map_mul,mulVec_mulVec]
  add_mem' := by
    rintro ⟨a,c⟩ ⟨b,d⟩ ⟨u,hu,ha⟩ ⟨w,hw,hb⟩
    refine ⟨u+w,hu.add hw,fun v => ?_⟩
    change f (u v + w v) = (aeval z).mapMatrix (a+b) *ᵥ f v
    rw [map_add,ha,hb,map_add,add_mulVec]
  algebraMap_mem' := by
    intro c
    refine ⟨c • 1,by simpa using WordPair.scale (Θ:=Θ) (χ:=χ) c WordPair.unit,fun v => ?_⟩
    change f (c • v) = (aeval z).mapMatrix
      (algebraMap ℝ (Matrix n n (MvPolynomial U ℝ)) c) *ᵥ f v
    rw [map_smul,Algebra.algebraMap_eq_smul_one,map_smul,map_one,smul_mulVec,one_mulVec]

omit [DecidableEq U] in
lemma annihilate (g : Slots U D n) (r : ℝ)
    (hs : CanSeparate (family g) (fun X => r*X.trace))
    (currents : ∀ (X : Matrix D D ℝ) (e : ℕ),
      ∃ u, WordPair Θ χ u (r*X.trace) ∧
        ∀ v, f (u v) = (aeval z).mapMatrix (current (family g) X e) *ᵥ f v) :
    ∃ u, WordPair Θ χ u 1 ∧ ∀ v, f (u v) = 0 := by
  let C := interpreted Θ χ f z
  have h : ContainsCurrents C (lifted (family g)) (fun X => r*X.trace) :=
    fun X e => currents X e
  obtain ⟨u,hu,hz⟩ := hs C h
  exact ⟨u,hu,fun v => by simpa only [map_zero,zero_mulVec] using hz v⟩

end Character

section Simultaneous
variable {M Γ I : Type} [AddCommGroup M] [Module ℝ M]
    {Θ : Γ → End ℝ M} {χ : Γ → ℝ}

/-- A finite product handles arbitrarily many homogeneous components.
Only the support of the original chain has to be finite. -/
lemma simultaneous (N : I → Submodule ℝ M)
    (keep : ∀ i j, Stable (Θ j) (N i))
    (kill : ∀ i, ∃ u, WordPair Θ χ u 1 ∧ ∀ v, u v ∈ N i)
    (v : M) (fin : ∃ s : Finset I, ∀ i ∉ s, v ∈ N i) :
    ∃ u, WordPair Θ χ u 1 ∧ ∀ i, u v ∈ N i := by
  classical
  obtain ⟨s,hs⟩ := fin
  have partialKill (s : Finset I) :
      ∃ u, WordPair Θ χ u 1 ∧ ∀ i ∈ s, ∀ w, u w ∈ N i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,WordPair.unit,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨u,hu,hz⟩ := ih
      obtain ⟨w,hw,hwz⟩ := kill j
      refine ⟨w*u,by simpa using hw.prod hu,?_⟩
      intro i hi x
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hwz _
      · have hw' := (hw.eigen (K:=N i) (z:=0) (keep i) (fun k => by simp)).1
        exact hw' (hz i hi x)
  obtain ⟨u,hu,ha⟩ := partialKill s
  refine ⟨u,hu,fun i => ?_⟩
  by_cases h : i ∈ s
  · exact ha i h _
  · exact (hu.eigen (K:=N i) (z:=0) (keep i) (fun k => by simp)).1 (hs i h)

end Simultaneous
end HaefligerThurston.HigherReal
