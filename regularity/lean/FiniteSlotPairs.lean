import FiniteSlotFragment
import SlitPairs

/-!
# Restricting all fiber-difference equations to a common finite set

Representatives are chosen inside the prescribed support. The same
support can therefore be used even for infinitely many different
observations and integer rows of coefficients.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement
open ThinArray.Slit (pairs pairs_grade)

variable {M : Model} {n m : ℕ} {z : M.A} {P Q : M.obj n → Prop}
  {R S : M.obj n → M.obj n → Prop} {x y : M.obj n}

lemma span_mono (e : ∀ x, P x → Q x) : span M n P ≤ span M n Q := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,e x hx,rfl⟩

lemma pair_gen (h : R x y) : gen x - gen y ∈ pairs M n R :=
  AddSubgroup.subset_closure ⟨x,y,h,rfl⟩

lemma pair_mono (e : ∀ x y, R x y → S x y) : pairs M n R ≤ pairs M n S := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨x,y,hx,rfl⟩
  exact ⟨x,y,e x y hx,rfl⟩

lemma span_finite (h : z ∈ span M n P) :
    ∃ F : Set (M.obj n), F.Finite ∧ (∀ x ∈ F, P x) ∧ z ∈ span M n (· ∈ F) := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨∅,Set.finite_empty,by simp,AddSubgroup.zero_mem _⟩
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨{x},Set.finite_singleton _,by simpa using hx,span_gen (Set.mem_singleton x)⟩
  | neg _ _ ih =>
    obtain ⟨F,hF,hp,hz⟩ := ih
    exact ⟨F,hF,hp,AddSubgroup.neg_mem _ hz⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨F,hF,hp,hz⟩ := ih
    obtain ⟨G,hG,hq,hy⟩ := ik
    refine ⟨F ∪ G,hF.union hG,fun x h => h.elim (hp x) (hq x),AddSubgroup.add_mem _ ?_ ?_⟩
    · exact span_mono (fun _ h => Or.inl h) hz
    exact span_mono (fun _ h => Or.inr h) hy

lemma block_finite (h : z ∈ M.block n) :
    ∃ F : Set (M.obj n), F.Finite ∧ z ∈ span M n (· ∈ F) := by
  have e : M.block n ≤ span M n (fun _ => True) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact span_gen trivial
  obtain ⟨F,hF,_,hz⟩ := span_finite (e h)
  exact ⟨F,hF,hz⟩

def byDegree {V : Type} [AddCommGroup V] (f : M.obj n → V) : M.A →+ V :=
  have : Nonempty (M.obj n) := ⟨M.base n⟩
  FreeAbelianGroup.lift (fun v => f (Function.invFun (Sigma.mk n : M.obj n → Σ k, M.obj k) v))

lemma byDegree_gen {V : Type} [AddCommGroup V] (f : M.obj n → V) (x : M.obj n) :
    byDegree f (gen x) = f x := by
  have : Nonempty (M.obj n) := ⟨M.base n⟩
  have inj : Function.Injective (Sigma.mk n : M.obj n → Σ k, M.obj k) :=
    fun _ _ h => (Sigma.mk.inj h).2.eq
  rw [byDegree,gen,FreeAbelianGroup.lift_apply_of,Function.leftInverse_invFun inj x]

open scoped Classical in
def chooseGen (P : M.obj n → Prop) : M.A :=
  if h : ∃ x, P x then gen h.choose else 0

lemma restrict_pairs (e : Equivalence R) (h : z ∈ span M n P) (k : z ∈ pairs M n R) :
    z ∈ pairs M n (fun x y => P x ∧ P y ∧ R x y) := by
  classical
  let T := fun x y => P y ∧ R x y
  let g := byDegree (M:=M) (fun x => chooseGen (M:=M) (T x))
  have hg : g z = 0 := by
    apply eq_of_span (f:=g) (g:=0) _ k
    rintro _ ⟨x,y,hx,rfl⟩
    have et : T x = T y := by
      ext u
      exact and_congr_right fun _ =>
        ⟨fun hu => e.trans (e.symm hx) hu,fun hu => e.trans hx hu⟩
    unfold g
    rw [map_sub,byDegree_gen,byDegree_gen,et,sub_self,AddMonoidHom.zero_apply]
  have p : z - g z ∈ pairs M n (fun x y => P x ∧ P y ∧ R x y) := by
    apply map_of_span (f:=AddMonoidHom.id M.A - g) _ h
    rintro _ ⟨x,hx,rfl⟩
    have ht : ∃ y, T x y := ⟨x,hx,e.refl x⟩
    unfold g
    rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,byDegree_gen,chooseGen,dite_eq_left ht]
    exact pair_gen ⟨hx,ht.choose_spec⟩
  rwa [hg,sub_zero] at p

end HaefligerThurston.FiniteSlot
