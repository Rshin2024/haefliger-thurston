import HigherRealTorusColumns

/-! Width and support of all lower terms produced by one matrix pass.
An old row acts on simultaneous ratios by g ↦ a g b⁻¹. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M l : ℕ}
    {U V W : Set G} {R T Z : Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

def Actor (h : I → ℕ) (S : Set I) (i : I) (V W : Set G) (Z R : Set (G × G)) (x : Col I G) :=
  ∃ j ∈ S, ∃ m, h j + (m+1) = h i ∧ ∃ u : List G, u.length = m+1 ∧
    sends u V W ∧ sendsPair u Z R ∧ x = single j (simplex u)

structure Pass (X : Matrix (shape G) h) (S : Set I) (p s n M k : ℕ)
    (U W : Set G) (Z T : Set (G × G)) where
  degree : s + (n+1) = p
  mid : Set G
  prep : Set (G × G)
  formulas : Approx n U mid prep T k
  relax : U ⊆ W
  keep : Z ⊆ T
  rows : ∀ i ∈ S, h i < p → Terms (Actor h S i mid W Z prep) M (X.row i)

namespace Pass

variable (P : Pass X S p s n M k U W Z T)

def applyTop := atHeight h s P.formulas.forward
def applyBoundary := atHeight h s P.formulas.previous

lemma filling (a : Terms (Lower h S p (s+1) U) l x) :
    Terms (Applied h S p s P.mid) (l * (2^(n+2)*k)) (P.applyTop x) := by
  apply a.map
  rintro _ ⟨i,hi,_,j,z,hj,hz,rfl⟩
  by_cases e : h i = s
  · have hj' : j = n+1 := by have := P.degree;omega
    subst j
    rw [applyTop,height_on _ e]
    apply Terms.signed
    apply (P.formulas.forward_terms hz).change (singleAddHom i)
    exact fun a ha => ⟨i,hi,e,n+2,a,by omega,ha,rfl⟩
  · rw [applyTop,height_off _ e];exact Terms.empty

include P in
lemma lower_extend (a : Terms (Applied h S p s P.mid) l x) :
    Terms (Lower h S p s W) (l * (M*2^p)) (Wall.extend X.row x) := by
  apply a.map
  rintro _ ⟨i,hi,e,j,z,hj,hz,rfl⟩
  rw [extend_single]
  have hp := P.degree
  apply (P.rows i hi (by omega)).map
  rintro _ ⟨r,hr,m,hm,v,hv,hu,_,rfl⟩
  rw [act_single]
  have h := (mix_hall hv hu hz).enlarge
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m+j ≤ p by omega))
  apply h.change (singleAddHom r)
  exact fun a ha => ⟨r,hr,by omega,m+j,a,by omega,ha,rfl⟩

lemma upper_extend (a : Terms (Upper h S p (s+1) Z) l y) :
    Terms (Upper h S p s T) (l * (M*(2^p * (2^(n+1)*k))))
      (P.applyBoundary (Wall.extend X.row y)) := by
  apply a.map (P.applyBoundary.comp (Wall.extend X.row))
  rintro _ ⟨i,hi,⟨_,ihi⟩,j,z,hj,hz,rfl⟩
  rw [AddMonoidHom.comp_apply,extend_single]
  apply (P.rows i hi ihi).map (P.applyBoundary.comp (Wall.act z))
  rintro _ ⟨r,hr,m,hm,v,hv,_,hu,rfl⟩
  rw [AddMonoidHom.comp_apply,act_single,applyBoundary]
  by_cases e : h r = s
  · rw [height_on _ e]
    apply Terms.signed
    have hp := P.degree
    have hh := (mix_twin hv hu hz).enlarge
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m+j ≤ p by omega))
    rw [show m+j=n by omega] at hh
    apply hh.map ((singleAddHom r).comp P.formulas.previous)
    intro w hw
    exact (P.formulas.previous_terms hw).change (singleAddHom r)
      (fun a ha => ⟨r,hr,by omega,n+1,a,by omega,ha,rfl⟩)
  · rw [height_off _ e];exact Terms.empty

lemma annihilate_lower (a : Terms (Lower h S p (s+1) U) l x) :
    P.applyBoundary (Wall.extend X.row x) = 0 := by
  have h₁ : x ∈ low (Normal G) h (s+1) := by
    apply a.mem
    rintro _ ⟨i,_,hi,j,v,_,_,rfl⟩
    exact single_low _ hi
  have h₂ := extension_low X.small h₁
  ext i
  rw [applyBoundary,atHeight,diag_coeff]
  split
  · rename_i he
    have e : Wall.extend X.row x i = 0 := by
      by_contra hn
      exact (low_iff.mp h₂ i (Finsupp.mem_support_iff.mpr hn)).ne he
    rw [e,map_zero,Finsupp.zero_apply]
  · rfl

lemma annihilate_upper (a : Terms (Upper h S p (s+1) Z) l y) :
    P.applyBoundary (vert G h y) = 0 := by
  apply terms_zero a (f:=P.applyBoundary.comp (vert G h))
  rintro _ ⟨i,_,⟨hi,_⟩,j,v,_,_,rfl⟩
  rw [AddMonoidHom.comp_apply,vert_val,sign_natural,applyBoundary,
    height_off _ (by omega : h i ≠ s),map_zero]

lemma relation (a : Terms (Lower h S p (s+1) U) l x)
    (c : Terms (Upper h S p (s+1) Z) l y) (e : classes (X.d (x+y)) = 0) :
    P.applyBoundary (vert G h x) = -P.applyBoundary (Wall.extend X.row y) := by
  have ht : P.applyBoundary (X.d (x+y)) = 0 := by
    apply height_zero _ e
    intro g z
    simp only [Approx.previous,AddMonoidHom.comp_apply,toBar_shift]
  change P.applyBoundary (vert G h (x+y) + Wall.extend X.row (x+y)) = 0 at ht
  rw [map_add,map_add,map_add,map_add,map_add,P.annihilate_lower a,
    P.annihilate_upper c,add_zero,zero_add] at ht
  exact eq_neg_of_add_eq_zero_left ht

end Pass
end HaefligerThurston.Prelim
