import ThinArrayTruncate

/-!
# Localized conjugation and exact fragmentation into two support marks

The cut conjugator is chosen once for an entire finite list. For
fragmentation the second factor is the actual quotient of the original
map and its cutoff. Only one cutoff is required for a binary split.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Region
open Filter Set

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}
  {U V : Region a E} {w v : Witness a} {R S : ℝ}

def Held (g : U.mark) (w : Witness a) (R : ℝ) :=
  ∃ (x : I → Equiv.Perm E) (h : Fast w x), g.val = h.classOf ∧
    ∀ᶠ i in cofinite, ∀ p ∉ U.zone w R i, x i p = p

lemma Held.enlarge {g : U.mark} (h : Held g w R) (h₁ : v.val ≤ w.val)
    (h₂ : 0 ≤ R) (h₃ : R ≤ S) : Held g v S := by
  obtain ⟨x,hx,he,hs⟩ := h
  refine ⟨x,hx.relax h₁,he,?_⟩
  filter_upwards [hs] with i hi
  exact fun p hp => hi p (fun he => hp (U.grow h₁ h₂ h₃ _ he))

lemma list_zone (l : List U.mark) :
    ∃ (w : Witness a) (R : ℝ), 0 ≤ R ∧ ∀ g ∈ l, Held g w R := by
  induction l with
  | nil => exact ⟨a.initial,0,le_rfl,by simp⟩
  | cons g l ih =>
    obtain ⟨w,x,h,⟨R,hr,hR⟩,e⟩ := out g.property
    obtain ⟨v,S,hs,k⟩ := ih
    refine ⟨w.meet v,max R S,hr.trans (le_max_left ..),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|he
    · exact (show Held z w R from ⟨x,h,e,hR⟩).enlarge (w.left v) hr (le_max_left ..)
    · exact (k _ he).enlarge (w.right v) hs (le_max_right ..)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma agree_conj {T : Set E} {x y z : Equiv.Perm E}
    (e : ∀ p ∈ T, y p = x p) (f : ∀ p ∉ T, z p = p) :
    x*z*x⁻¹ = y*z*y⁻¹ := by
  have maps : MapsTo z T T := by
    intro p hp
    by_contra hn
    exact hn ((z.injective (f _ hn)).symm ▸ hp)
  apply Equiv.ext
  intro q
  simp only [Equiv.Perm.mul_apply]
  by_cases h : x⁻¹ q ∈ T
  · have eq : y⁻¹ q = x⁻¹ q := y.symm_apply_eq.mpr (by rw [e _ h];exact (x.apply_symm_apply q).symm)
    rw [eq,e _ (maps h)]
  · have hn : y⁻¹ q ∉ T := by
      intro hp
      have eq : x⁻¹ q = y⁻¹ q := x.symm_apply_eq.mpr
        (by rw [← e _ hp];exact (y.apply_symm_apply q).symm)
      exact h (eq.symm ▸ hp)
    rw [f _ h,f _ hn]
    exact (x.apply_symm_apply q).trans (y.apply_symm_apply q).symm

variable [FiniteDimensional ℝ E]

theorem Cuttable.cutoff (hc : U.Cuttable) : Tail.Discrete.Cutoff U.mark := by
  intro g l
  obtain ⟨w,x,hx,rfl⟩ := ambient_out g
  obtain ⟨v,R,hr,he⟩ := list_zone l
  have h := hx.relax (w.left v)
  obtain ⟨y,hy,hs,hk⟩ := hc.localize h hr
  refine ⟨⟨hy.classOf,⟨_,y,hy,hs,rfl⟩⟩,?_⟩
  intro u hu
  obtain ⟨z,hz,ez,hZ⟩ := (he u hu).enlarge (w.right v) hr le_rfl
  rw [ez]
  apply Subtype.ext
  change germ x * germ z * (germ x)⁻¹ = germ y * germ z * (germ y)⁻¹
  rw [← map_inv,← map_inv,← map_mul,← map_mul,← map_mul,← map_mul,germ_eq]
  filter_upwards [hk,hZ] with i hi hj
  exact agree_conj hi.1 hj

theorem Cuttable.mark_union (hc : U.Cuttable) (V : Region a E) :
    (U.union V).mark = U.mark ⊔ V.mark := by
  apply le_antisymm _ (mark_union_le U V)
  intro g hg
  obtain ⟨w,x,h,⟨R,hr,hR⟩,rfl⟩ := out hg
  obtain ⟨y,hy,hs,he⟩ := hc.localize h hr
  have hu : hy.classOf ∈ U.mark := ⟨w,y,hy,hs,rfl⟩
  have hv : V.Fits w (y⁻¹*x) := by
    refine ⟨R,hr,?_⟩
    filter_upwards [he,hR] with i hi hj
    intro z hz
    have hh : y i z = x i z := by
      by_cases hu : z ∈ U.zone w R i
      · exact hi.1 _ hu
      · have e := hj z (fun p => Or.elim p hu hz)
        exact (hi.2 z e).trans e.symm
    rw [Pi.mul_apply,Equiv.Perm.mul_apply,Pi.inv_apply,← hh]
    exact (y i).symm_apply_apply _
  have hf : (hy.inv.mul h).classOf ∈ V.mark := ⟨w,_,_,hv,rfl⟩
  rw [hy.inv.class_mul h,hy.class_inv] at hf
  rw [← mul_inv_cancel_left hy.classOf h.classOf]
  exact Subgroup.mul_mem _ ((show U.mark ≤ U.mark ⊔ V.mark from le_sup_left) hu)
    ((show V.mark ≤ U.mark ⊔ V.mark from le_sup_right) hf)

end HaefligerThurston.ThinArray.Region
