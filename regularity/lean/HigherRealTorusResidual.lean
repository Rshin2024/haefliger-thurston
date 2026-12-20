import HigherRealTorusPass

/-! Splitting the residual into the new paired layer and the untouched
lower layers. Every identity here is in the actual constant-right
coinvariants of the matrix columns. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired

lemma split_terms {A B Y : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
    {P : A → Prop} {Q R : B → Prop} {a : A} {n k l : ℕ}
    (h : Terms P n a) (f : A →+ Y) (g : B →+ Y)
    (e : ∀ a, P a → ∃ x y, Terms Q k x ∧ Terms R l y ∧ f a = g (x+y)) :
    ∃ x y, Terms Q (n*k) x ∧ Terms R (n*l) y ∧ f a = g (x+y) := by
  induction h with
  | zero => exact ⟨0,0,.empty,.empty,by simp⟩
  | single p => rw [one_mul,one_mul];exact e _ p
  | neg _ ih =>
    obtain ⟨x,y,hx,hy,he⟩ := ih
    exact ⟨_,_,hx.neg,hy.neg,by rw [map_neg,he,←map_neg,neg_add]⟩
  | add _ _ i j =>
    obtain ⟨x,y,hx,hy,he⟩ := i
    obtain ⟨z,w,hz,hw,he'⟩ := j
    rw [add_mul,add_mul]
    exact ⟨_,_,hx.add hz,hy.add hw,by rw [map_add,he,he',←map_add,add_add_add_comm]⟩
  | enlarge _ l ih =>
    obtain ⟨x,y,hx,hy,he⟩ := ih
    exact ⟨_,_,hx.enlarge (Nat.mul_le_mul_right _ l),hy.enlarge (Nat.mul_le_mul_right _ l),he⟩

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M l : ℕ}
    {U V W : Set G} {R T Z : Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

namespace Pass
variable (P : Pass X S p s n M k U W Z T)

def residual : Col I G →+ Col I G :=
  AddMonoidHom.id _ - (vert G h).comp P.applyTop - P.applyBoundary.comp (vert G h)

lemma residual_apply (x : Col I G) :
    P.residual x = x - vert G h (P.applyTop x) - P.applyBoundary (vert G h x) := rfl

lemma residual_off (e : h i ≠ s) (a : Normal G) : P.residual (single i a) = single i a := by
  rw [residual_apply,applyTop,height_off _ e,map_zero,sub_zero,vert_val,sign_natural,
    applyBoundary,height_off _ e,map_zero,sub_zero]

lemma residual_on (e : h i = s) (a : Normal G) :
    P.residual (single i a) =
      single i (a - d G (P.formulas.forward a) - P.formulas.previous (d G a)) := by
  rw [residual_apply,applyTop,height_on _ e,sign_natural,vert_val,sign_twice,
    vert_val,sign_natural,applyBoundary,height_on _ e,sign_twice,single_sub,single_sub]

lemma separate (a : Terms (Lower h S p (s+1) U) l x) :
    ∃ z w, Terms (Lower h S p s W) l z ∧ Terms (Upper h S p s T) (l*(2^(n+2)*k)) w ∧
      classes (P.residual x) = classes (z+w) := by
  suffices ∃ z w, Terms (Lower h S p s W) (l*1) z ∧
      Terms (Upper h S p s T) (l*(2^(n+2)*k)) w ∧ classes (P.residual x) = classes (z+w) by
    simpa using this
  apply split_terms a (classes.comp P.residual) classes
  rintro _ ⟨i,hi,h₀,j,u,hj,hu,rfl⟩
  rw [AddMonoidHom.comp_apply]
  by_cases e : h i = s
  · have hp := P.degree
    have he : j = n+1 := by omega
    subst j
    have ht := P.formulas.noise_terms hu
    refine ⟨0,single i (P.formulas.noise u),.empty,?_,?_⟩
    · apply ht.change (singleAddHom i)
      exact fun a ha => ⟨i,hi,by omega,n+1,a,hj,ha,rfl⟩
    · obtain ⟨v,he,_,rfl⟩ := hu
      rw [zero_add,residual_on _ e]
      exact (P.formulas.noise_eq (classes_at i) he).symm
  · exact ⟨single i u,0,.single ⟨i,hi,by omega,j,u,hj,hu.weaken P.relax,rfl⟩,.empty,
      by rw [residual_off _ e,add_zero]⟩

lemma step_eq (a : Terms (Lower h S p (s+1) U) l x)
    (c : Terms (Upper h S p (s+1) Z) l y) (e : classes (X.d (x+y)) = 0) :
    (x+y) - X.d (P.applyTop x) =
      P.residual x - Wall.extend X.row (P.applyTop x) +
        (y - P.applyBoundary (Wall.extend X.row y)) := by
  rw [residual_apply,P.relation a c e,Matrix.d,total,AddMonoidHom.add_apply]
  change x+y - (vert G h (P.applyTop x) + _) = _
  abel

end Pass
end HaefligerThurston.Prelim
