import HopfFormula

/-!
# Fixed finite commutator templates

The two output lists have the types used by the summation argument.
The entries of the first list are individual free symbols. In the
second list, each right argument lies in the relation subgroup.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Summation Local.Integral groupHomology Finsupp
open scoped commutatorElement

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

/-- Reverse the commutator while retaining the constraint on its second slot. -/
lemma inverse_pair (u v : G) : ⁅v*u*v⁻¹,v⁻¹⁆ = ⁅u,v⁆⁻¹ := by
  simp only [commutatorElement_def]
  group

lemma reverse_relative (K : Subgroup G) (w : Word G)
    (h : ∀ p ∈ w, p.2 ∈ K) :
    ∃ t : Word G, val t = (val w)⁻¹ ∧ ∀ p ∈ t, p.2 ∈ K := by
  induction w with
  | nil => exact ⟨[], by simp [val], by simp⟩
  | cons x xs ih =>
    obtain ⟨t,ht,hK⟩ := ih (fun p hp => h p (List.mem_cons_of_mem x hp))
    refine ⟨t ++ [(x.2*x.1*x.2⁻¹,x.2⁻¹)], ?_, ?_⟩
    · rw [val_append, val_singleton, inverse_pair, ht, val, mul_inv_rev]
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact hK _ hp
      · rw [List.mem_singleton.mp hp]
        exact K.inv_mem (h x (List.mem_cons_self ..))

lemma relative_iff (K : Subgroup G) (g : G) :
    g ∈ ⁅(⊤ : Subgroup G),K⁆ ↔ ∃ w : Word G, val w = g ∧ ∀ p ∈ w, p.2 ∈ K := by
  constructor
  · rw [Subgroup.commutator_def]
    intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨u,_,v,hv,rfl⟩ := hx
      exact ⟨[(u,v)], val_singleton u v, by simpa⟩
    | one => exact ⟨[], rfl, by simp⟩
    | mul x y _ _ ix iy =>
      obtain ⟨u,rfl,hu⟩ := ix
      obtain ⟨v,rfl,hv⟩ := iy
      refine ⟨u ++ v, val_append u v, ?_⟩
      intro p hp
      exact (List.mem_append.mp hp).elim (hu p) (hv p)
    | inv x _ ix =>
      obtain ⟨u,rfl,hu⟩ := ix
      exact reverse_relative K u hu
  · rintro ⟨w,rfl,h⟩
    induction w with
    | nil => exact Subgroup.one_mem _
    | cons x xs ih =>
      exact Subgroup.mul_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (h x (List.mem_cons_self ..)))
        (ih (fun p hp => h p (List.mem_cons_of_mem x hp)))

lemma commutator_iff (g : G) : g ∈ commutator G ↔ ∃ w : Word G, val w = g := by
  rw [commutator_def, relative_iff]
  simp

lemma val_commutator (w : Word G) : val w ∈ commutator G :=
  (commutator_iff _).mpr ⟨w,rfl⟩

theorem induced_one_zero_iff (f : G →* H) :
    induced f 1 = 0 ↔ ∀ x, ∃ w : Word H, val w = f x := by
  constructor
  · intro h x
    exact (commutator_iff _).mp (image_mem_commutator f x (by rw [h,LinearMap.zero_apply]))
  · intro h
    let l : (G →₀ ℤ) →ₗ[ℤ] Homology G 1 :=
      (H1π (trivialRep G)).hom.comp (cycles₁IsoOfIsTrivial (trivialRep G)).inv.hom
    have e : (induced f 1).comp l = 0 := by
      apply lhom_ext
      intro x n
      have e : single x n = n • single x (1:ℤ) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [e, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      change induced f 1 (H1π (trivialRep G) (edge x)) = 0
      rw [induced_edge]
      apply (H1AddEquivOfIsTrivial (trivialRep H)).injective
      rw [edge, H1AddEquivOfIsTrivial_single, map_zero]
      have hx := (commutator_iff _).mpr (h x)
      rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hx
      rw [hx, ofMul_one, TensorProduct.zero_tmul]
    apply LinearMap.ext
    intro a
    apply H1_induction_on (C := fun a => induced f 1 a = 0) a
    intro z
    have hz : (cycles₁IsoOfIsTrivial (trivialRep G)).inv z.val = z := Subtype.ext rfl
    have k := LinearMap.congr_fun e z.val
    change induced f 1 (H1π (trivialRep G) ((cycles₁IsoOfIsTrivial _).inv z.val)) = 0 at k
    rwa [hz] at k

/-- S is a product of commutators of *letters*, with no relations imposed. -/
def freeVal (s : Word G) : FreeGroup G := val (onWord FreeGroup.of s)

@[simp] lemma eval_freeVal (s : Word G) : FreeGroup.prod (freeVal s) = val s := by
  rw [freeVal, ← val_map]
  simp [onWord, Function.comp_def]

def defect (l r m : B →* G) (s : Word B) : FreeGroup G :=
  FreeGroup.map l (freeVal s) * FreeGroup.map r (freeVal s) * (FreeGroup.map m (freeVal s))⁻¹

lemma defect_numer (l r m : B →* G) (s : Word B)
    (faces : l (val s) * r (val s) = m (val s)) : defect l r m s ∈ numer G := by
  constructor
  · change FreeGroup.prod (defect l r m s) = 1
    simp [defect, faces]
  · have h : freeVal s ∈ commutator (FreeGroup B) := val_commutator _
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (preserves_commutator _ h) (preserves_commutator _ h))
      (Subgroup.inv_mem _ (preserves_commutator _ h))

lemma map_defect (p : G →* H) (l r m : B →* G) (s : Word B) :
    FreeGroup.map p (defect l r m s) = defect (p.comp l) (p.comp r) (p.comp m) s := by
  simp only [defect, map_mul, map_inv, FreeGroup.map.comp, MonoidHom.coe_comp]

/-- The precise free-group conclusion equivalent to vanishing of one H₂ class. -/
theorem defect_iff (p : G →* H) (l r m : B →* G) (s : Word B)
    (faces : l (val s) * r (val s) = m (val s)) :
    (∃ t : Word (FreeGroup H), val t = defect (p.comp l) (p.comp r) (p.comp m) s ∧
      ∀ e ∈ t, FreeGroup.prod e.2 = 1) ↔
    induced p 2 (wordClass G ⟨_,defect_numer l r m s faces⟩).toAdd = 0 := by
  rw [← relator_test]
  change _ ↔ FreeGroup.map p (defect l r m s) ∈ denom H
  rw [map_defect]
  exact (relative_iff (rels H) _).symm

/-- Once S is chosen, every compatible triple of substitutions has a
fixed finite defect factorization. No target group or face was used to choose S. -/
theorem uniform_word (i : A →* B) (x : A)
    (h₁ : induced i 1 (H1π (trivialRep A) (edge x)) = 0) :
    ∃ s : Word B, FreeGroup.prod (freeVal s) = i x ∧
    ∀ {G H : Type} [Group G] [Group H] (p : G →* H) (l r m : B →* G),
      induced p 2 = 0 → l (i x) * r (i x) = m (i x) →
      ∃ t : Word (FreeGroup H), val t = defect (p.comp l) (p.comp r) (p.comp m) s ∧
        ∀ e ∈ t, FreeGroup.prod e.2 = 1 := by
  obtain ⟨s,hs⟩ := (commutator_iff _).mp (image_mem_commutator i x h₁)
  refine ⟨s, (eval_freeVal s).trans hs, ?_⟩
  intro G H _ _ p l r m h₂ faces
  apply (defect_iff p l r m s (by rw [hs]; exact faces)).mpr
  rw [h₂, LinearMap.zero_apply]

/-- The integral word identity with all face substitutions and both
stage maps as explicit inputs. Each list precedes any evaluation. -/
theorem fixed_words (i : A →* B) (p : G →* H) (l r m : B →* G) (x : A)
    (h₁ : induced i 1 = 0) (h₂ : induced p 2 = 0)
    (faces : l (i x) * r (i x) = m (i x)) :
    ∃ (s : Word B) (t : Word (FreeGroup H)),
      FreeGroup.prod (freeVal s) = i x ∧
      defect (p.comp l) (p.comp r) (p.comp m) s = val t ∧
      ∀ e ∈ t, FreeGroup.prod e.2 = 1 := by
  obtain ⟨s,hs,h⟩ := uniform_word i x (by rw [h₁, LinearMap.zero_apply])
  obtain ⟨t,ht,he⟩ := h p l r m h₂ faces
  exact ⟨s,t,hs,ht.symm,he⟩

end HaefligerThurston.Hopf
