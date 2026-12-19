import ChainRepeat

/-! A test valid on the support can be imposed on every occurrence
in a bounded formula without counting the erased entries. -/
noncomputable section
namespace HaefligerThurston.Homogeneous
open Wall Paths Refinement Refinement.Tuples Finsupp
variable {A M N I J B : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {W : Left L M} {U : Left L N} {p : ℕ}
variable {h : I → ℕ} {n k r : ℕ} (E : Alphabet L B)
open scoped Classical

lemma active_only {x : I →₀ A} {P : I → ℕ → A → Prop}
    {Q : (I →₀ A) → Prop} (f : Terms (Cut.entry h P n) k x)
    (u : ∀ i ∈ x.support, ∀ m z, h i+m=n → P i m z → Q (single i z)) :
    Terms Q k x := by
  let proj := diag (fun i => if i∈x.support then AddMonoidHom.id A else 0)
  have e : proj x=x := by
    apply Finsupp.ext
    intro i
    rw [show proj x i = _ from diag_coeff _ _ _]
    split
    · rfl
    · rename_i t
      rw [notMem_support_iff.mp t,map_zero]
  rw [←e,←mul_one k]
  apply f.map
  rintro _ ⟨i,m,z,t,w,rfl⟩
  dsimp only [proj]
  rw [diag_single]
  split
  · exact Terms.single (u _ (by assumption) _ _ t w)
  · rw [AddMonoidHom.zero_apply,single_zero];exact Terms.empty

end HaefligerThurston.Homogeneous
