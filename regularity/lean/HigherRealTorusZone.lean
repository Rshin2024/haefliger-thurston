import HigherRealTorusWindow

/-! Support tests and linear maps on Laurent coefficients. -/

noncomputable section
namespace HaefligerThurston.TorusJets.Loop
open Finsupp WeightedCE WeightedJets

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
  {B : Chart ι R} {S : Submodule ℚ (ι → R)} (s : Closed B S)
  {I K : Submodule ℚ (ι → R)}

def terms : Loop s →ₗ[ℚ] ℤ →₀ S := LinearMap.id

def zone (I : Submodule ℚ (ι → R)) : Submodule ℚ (Loop s) where
  carrier := {z | ∀ n, (terms s z n).val ∈ I}
  zero_mem' := fun _ => I.zero_mem
  add_mem' := fun h k i => I.add_mem (h i) (k i)
  smul_mem' := fun c _ h i => I.smul_mem c (h i)

lemma pure_mem (n : ℤ) {x : S} (h : x.val ∈ I) : pure s n x ∈ zone s I := by
  intro i
  change ((single n x : ℤ →₀ S) i).val ∈ I
  by_cases e : i = n
  · rw [e,single_eq_same];exact h
  · rw [single_eq_of_ne e];exact I.zero_mem

lemma terms_pure (i j : ℤ) (x : S) : terms s (pure s i x) j = if j=i then x else 0 := by
  change (single i x : ℤ →₀ S) j = _
  simp [Finsupp.single_apply,eq_comm]

lemma zone_mono (h : I ≤ K) : zone s I ≤ zone s K := fun _ hx n => h (hx n)

lemma zone_eq_top (h : S ≤ I) : zone s I = ⊤ :=
  top_unique fun _ _ n => h (terms s _ n).property

lemma zone_eq_bot (h : ∀ x ∈ I, x = 0) : zone s I = ⊥ := by
  apply bot_unique
  intro x hx
  apply (show Function.Injective (terms s) from fun _ _ e => e)
  exact Finsupp.ext fun i => Subtype.ext (h _ (hx i))

lemma zone_induction {Q : Loop s → Prop} {z : Loop s} (hz : z ∈ zone s I)
    (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x+y))
    (atom : ∀ n (x : S), x.val ∈ I → Q (pure s n x)) : Q z := by
  have he : ∑ i ∈ (terms s z).support, pure s i (terms s z i) = z := Finsupp.sum_single _
  rw [← he]
  exact Finset.sum_induction _ _ add zero (fun i _ => atom i _ (hz i))

lemma stable (h : ∀ x, ∀ y ∈ I, vfBracket B x y ∈ I) : Stable (zone s I) := by
  intro x y hy
  induction x using induction s with
  | zero => rw [zero_lie];exact Submodule.zero_mem _
  | add _ _ i j => rw [add_lie];exact Submodule.add_mem _ i j
  | one i u =>
    refine zone_induction s (Q:=fun y => ⁅pure s i u,y⁆ ∈ zone s I) hy ?_ ?_ ?_
    · rw [lie_zero];exact Submodule.zero_mem _
    · intro _ _ a b;rw [lie_add];exact Submodule.add_mem _ a b
    · intro j v hv
      rw [lie_pure]
      exact pure_mem s _ (h _ _ hv)

lemma distant (h : ∀ x ∈ I, ∀ y ∈ K, vfBracket B x y = 0) :
    Distant (zone s I) (zone s K) := by
  intro x hx y hy
  refine zone_induction s (Q:=fun x => ⁅x,y⁆ = 0) hx (zero_lie _) ?_ ?_
  · intro _ _ a b;rw [add_lie,a,b,add_zero]
  · intro i u hu
    refine zone_induction s (Q:=fun y => ⁅pure s i u,y⁆ = 0) hy (lie_zero _) ?_ ?_
    · intro _ _ a b;rw [lie_add,a,b,add_zero]
    · intro j v hv
      rw [lie_pure,show internal s u v = 0 from Subtype.ext (h _ hu _ hv),map_zero]

def map (u : S →ₗ[ℚ] S) : Loop s →ₗ[ℚ] Loop s := Finsupp.mapRange.linearMap u

def toFull (u : (ι → R) →ₗ[ℚ] ι → R) : Loop s →ₗ[ℚ] Total B :=
  Finsupp.mapRange.linearMap ((u.comp S.subtype).codRestrict ⊤ fun _ => Submodule.mem_top)

def ofFull (u : (ι → R) →ₗ[ℚ] S) : Total B →ₗ[ℚ] Loop s :=
  Finsupp.mapRange.linearMap (u.comp (⊤ : Submodule ℚ (ι → R)).subtype)

lemma map_pure (u : S →ₗ[ℚ] S) (n : ℤ) (x : S) :
    map s u (pure s n x) = pure s n (u x) := by
  change Finsupp.mapRange.linearMap u (single n x) = _
  rw [Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_single];rfl

lemma toFull_pure (u : (ι → R) →ₗ[ℚ] ι → R) (n : ℤ) (x : S) :
    toFull s u (pure s n x) = atom B n (u x.val) := by
  change Finsupp.mapRange.linearMap ((u.comp S.subtype).codRestrict ⊤ (fun _ => Submodule.mem_top)) (single n x) = _
  rw [Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_single];rfl

lemma ofFull_pure (u : (ι → R) →ₗ[ℚ] S) (n : ℤ) (x : ι → R) :
    ofFull s u (atom B n x) = pure s n (u x) := by
  change Finsupp.mapRange.linearMap _ (Finsupp.single n (⟨x,Submodule.mem_top⟩ : TotalCoeff ι R)) = _
  rw [Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_single];rfl

lemma map_graded (u : S →ₗ[ℚ] S) : (grading s).Graded (map s u) := by
  rintro i _ ⟨x,rfl⟩
  exact ⟨_,(map_pure s u i x).symm⟩

lemma toFull_graded (u : (ι → R) →ₗ[ℚ] ι → R) :
    Preserves (grading s) (weights B) (toFull s u) := by
  rintro i _ ⟨x,rfl⟩
  exact ⟨⟨u x.val,Submodule.mem_top⟩,(toFull_pure s u i x).symm⟩

lemma ofFull_graded (u : (ι → R) →ₗ[ℚ] S) :
    Preserves (weights B) (grading s) (ofFull s u) := by
  rintro i _ ⟨x,rfl⟩
  exact ⟨_,(ofFull_pure s u i x.val).symm⟩

end HaefligerThurston.TorusJets.Loop
