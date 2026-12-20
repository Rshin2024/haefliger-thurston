import FiniteDirect.SumRules

/-!
# From slotwise factorizations to commutation of lifts

A uniform finite list of pairs of arrays suffices. Its factors may use a
larger ball than the original arrays. They need no supplied support
condition in blank slots, since we explicitly mask those slots away.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F : Type} [Group G] [Group E] [Group F]

/-- Perfectness of the base from finite commutator factorizations of
admissible sequences, allowing an exceptional finite set of indices. -/
theorem perfect_of_sequences (S : Subgroup (ℕ → F)) (π : S →* G)
    (onto : Function.Surjective π)
    (germ : ∀ x y : S, (∃ N, ∀ ν ≥ N, x.val ν = y.val ν) → π x = π y)
    (words : ∀ x : S, ∃ w : Word S, ∃ N, ∀ ν ≥ N, (val w).val ν = x.val ν) :
    Perfect G := by
  intro g
  obtain ⟨x,rfl⟩ := onto g
  obtain ⟨w,h⟩ := words x
  exact ⟨onWord π w,(val_map π w).trans (germ _ _ h)⟩

def SameEventually (x y : Grid F) : Prop := ∃ N, ∀ ν ≥ N, ∀ r j, x (ν,r) j = y (ν,r) j

/-- L allows the larger supporting ball for the factors. Only on D
must the larger packing homomorphism agree with the original P. -/
structure LocalPacking (D : Subgroup (Grid F)) (P : Grid F → G) where
  L : Subgroup (Grid F)
  le : D ≤ L
  Q : L →* G
  extendsP : ∀ x, ∀ h : x ∈ D, Q ⟨x,le h⟩ = P x
  cut : ∀ x : L, ∀ m, mask m x.val ∈ L
  germ : ∀ x y : L, SameEventually x.val y.val → Q x = Q y
  words : ∀ x ∈ D, ∃ w : Word L, SameEventually (val w).val x

namespace LocalPacking
variable {D : Subgroup (Grid F)} {P : Grid F → G} (A : LocalPacking D P)

def clip (m : Cut) : A.L →* A.L where
  toFun x := ⟨mask m x.val,A.cut x m⟩
  map_one' := Subtype.ext (mask_one _)
  map_mul' x y := by
    apply Subtype.ext
    change mask m (x.val * y.val) = mask m x.val * mask m y.val
    funext i j
    by_cases h : m i j <;> simp [mask,h]

def restrictTo (x : Grid F) : A.L →* A.L := A.clip (fun i j => x i j ≠ 1)

lemma restrict_eq {x : Grid F} {u : A.L} (h : SameEventually u.val x) :
    SameEventually (A.restrictTo x u).val x := by
  obtain ⟨N,hh⟩ := h
  refine ⟨N,fun ν hn r j => ?_⟩
  change mask (fun i k => x i k ≠ 1) u.val (ν,r) j = x (ν,r) j
  by_cases e : x (ν,r) j = 1 <;> simp [mask,hh ν hn r j,e]

lemma restrict_commute {x y : Grid F} (hy : y ∈ D) (h : Apart x y) (u : A.L) :
    Commute ((A.Q.comp (A.restrictTo x)) u) (P y) := by
  rw [← A.extendsP y hy, MonoidHom.comp_apply]
  unfold Commute SemiconjBy
  rw [← map_mul,← map_mul]
  apply congrArg A.Q
  apply Subtype.ext
  funext i j
  change (A.restrictTo x u).val i j * y i j = y i j * (A.restrictTo x u).val i j
  rcases h i j with a | b
  · have e : (A.restrictTo x u).val i j = 1 := by
      change mask (fun i k => x i k ≠ 1) u.val i j = 1
      simp [mask,a]
    rw [e,one_mul,mul_one]
  · rw [b,mul_one,one_mul]

include A

/-- Provides `Packing.factors`. This proof only uses the larger packing
homomorphism, its invariance under eventual equality, and slotwise words. -/
theorem factors {x y : Grid F} (hx : x ∈ D) (hy : y ∈ D) (h : Apart x y) :
    Central.FactorsAgainst (P x) (P y) := by
  obtain ⟨w,hw⟩ := A.words x hx
  let q := A.Q.comp (A.restrictTo x)
  refine ⟨onWord q w, ?_, ?_⟩
  · rw [val_map, ← A.extendsP x hx]
    exact A.germ _ _ (A.restrict_eq hw)
  · intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨A.restrict_commute hy h a.1, A.restrict_commute hy h a.2⟩

theorem lifts (C : Central E G) {x y : Grid F} (hx : x ∈ D) (hy : y ∈ D)
    (h : Apart x y) {e f : E} (he : C.p e = P x) (hf : C.p f = P y) :
    Commute e f := by
  apply C.commute_of_factors
  rw [he,hf]
  exact A.factors hx hy h

end LocalPacking
end
end FiniteOrderTools.Summation
