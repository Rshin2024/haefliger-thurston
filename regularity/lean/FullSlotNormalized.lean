import FullSlotPairing
import VerticalEquivalence

/-!
# Finite matching followed by the signed normalized projection

A different pairing can be used at each slot and for each observation.
Their simultaneous finite partition is sufficient for actual membership
in the group of projected arrays.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Splicing
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Assembly FreeAbelianGroup
open scoped Classical

variable {M : Model} {A : Action M} {I E B J K Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Full I E B J A}
  (U : Splicing D) {n : ℕ} (P : Domain D.model.complex)

theorem collect (h : P.Respects U.masks) {z : D.model.A} (hz : z ∈ D.model.grade n)
    (e : Assembly.Split (fun S => (U.mask S).linear z ∈ P.fit n)) :
    D.evaluate z ∈ (U.slots P h).Q.chain n := by
  let Q := (U.slots P h).Q
  let f := fun S => clip S (D.evaluate z) ∈ Q.chain n
  have hs : Assembly.Split f := e.weaken (fun S hy => ⟨_,hy,U.eval_mask S hz⟩)
  have h₀ : f ∅ := by
    have he : clip ∅ (D.evaluate z) = 0 := by ext i;simp [clip_apply]
    unfold f
    rw [he]
    exact AddSubgroup.zero_mem _
  have ht : f univ := hs.collect h₀ (fun S T d a b => by
    unfold f
    rw [clip_union d]
    exact AddSubgroup.add_mem _ a b)
  have he : clip univ (D.evaluate z) = D.evaluate z := by ext i;simp [clip_apply]
  unfold f at ht
  rwa [he] at ht

variable {U} {Q : Equations D.action J} (h : U.Respects Q.compact)
  (g : ∀ j, U.Respects (Q.sheet j))

include h g in
lemma normalized_kept : (Vertical.normalized Q).Respects U.masks := by
  intro S n z hz
  obtain ⟨a,b⟩ := Vertical.normalized_iff.mp hz
  refine Vertical.normalized_iff.mpr ⟨observed _ h g S n _ a,?_⟩
  change Vertical.project _ ((U.mask S).linear z) = _
  rw [Vertical.project,← Vertical.norm.natural_map]
  exact congrArg (U.mask S).linear b

def signedSlots (U : Splicing D) (Q : Equations D.action J) (h : U.Respects Q.compact)
    (g : ∀ j, U.Respects (Q.sheet j)) := U.slots (Vertical.normalized Q) (normalized_kept h g)

theorem projected [Finite J] [Fintype K] (x y : K → D.Entry n)
    {R : Option J → I → K → K → Prop} (a : U.Uniform Q x y R)
    (e : ∀ i j, ∃ σ : Equiv.Perm K, ∀ k, R j i k (σ k)) :
    D.evaluate (Vertical.project D.model (signed D.model x y)) ∈
      (U.signedSlots Q h g).Q.chain n := by
  apply U.collect (Vertical.normalized Q) _ (Vertical.norm.grade (signed_grade x y))
  apply (U.paired Q x y a e).weaken
  intro S hs
  rw [Vertical.norm.natural_map]
  exact Vertical.projected hs

theorem balanced_projected [Finite J] [Fintype K] (x y : K → D.Entry n)
    (u v : Option J → I → K → Y)
    (a : U.Uniform Q x y (fun j i k l => u j i k = v j i l))
    (e : ∀ i j, ∑ k, of (u j i k) = ∑ k, of (v j i k)) :
    D.evaluate (Vertical.project D.model (signed D.model x y)) ∈
      (U.signedSlots Q h g).Q.chain n :=
  projected h g x y a (fun i j => Assembly.Pairing.permutation _ _ (e i j))

lemma signed_eval (z : D.model.A) (i : I) :
    D.evaluate (Vertical.project D.model z) i =
    Vertical.project (FiniteSlot.model E) (D.evaluate z i) :=
  Vertical.norm.natural_map (D.atSlot i) z

end HaefligerThurston.FiniteSlot.Splicing
