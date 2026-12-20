import FiniteDirect.StripMayer
import Disproof.GGlue

/-! # Potentials for compatible cycle differences

On adding a part, prescribe its potential over each old intersection.
The triple law makes the prescriptions agree there on cycles.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open scoped Classical

theorem potentials {X : Obj} {α V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}
    (P : α → Part X) (S : Finset α) (r : X.Reduced)
    (low : ∀ T ⊆ S, T.Nonempty → Acyclic (Part.all P T).obj m)
    (F : α → α → X.Ch (m+1) →ₗ[ℤ] V)
    (triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ z : X.Ch (m+1),
      (P i).Support z → (P j).Support z → (P k).Support z → X.d m z = 0 →
      F i k z = F i j z + F j k z) :
    ∃ A : α → X.Ch (m+1) →ₗ[ℤ] V, ∀ i ∈ S, ∀ j ∈ S, ∀ z : X.Ch (m+1),
      (P i).Support z → (P j).Support z → X.d m z = 0 →
      A i z - A j z = F i j z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert t S ht ih =>
    have s := Finset.subset_insert t S
    have hmem : t ∈ insert t S := Finset.mem_insert_self ..
    obtain ⟨A,hA⟩ := ih (fun T hT => low T (hT.trans s))
      (fun i hi j hj k hk => triple i (s hi) j (s hj) k (s hk))
    have hlow : ∀ T ⊆ S, T.Nonempty →
        Acyclic (Part.all (fun j => (P t).inter (P j)) T).obj m := by
      intro T hT hne
      rw [Part.all_inter P t T hne]
      exact low _ (Finset.insert_subset_insert t hT) ⟨t,Finset.mem_insert_self ..⟩
    let D := fun j => A j + F t j
    have agree : ∀ i ∈ S, ∀ j ∈ S, ∀ z : X.Ch (m+1),
        ((P t).inter (P i)).Support z → ((P t).inter (P j)).Support z →
        X.d m z = 0 → D i z = D j z := by
      intro i hi j hj z hz hz' he
      have hzt : (P t).Support z := hz.mono fun _ h => h.1
      have hzi : (P i).Support z := hz.mono fun _ h => h.2
      have hzj : (P j).Support z := hz'.mono fun _ h => h.2
      change A i z + F t i z = A j z + F t j z
      rw [triple t hmem i (s hi) j (s hj) z hzt hzi hzj he, ← hA i hi j hj z hzi hzj he]
      abel
    obtain ⟨B,hB⟩ := glue (fun j => (P t).inter (P j)) S r hlow D agree
    have diff (i : α) (hi : i ∈ S) (z : X.Ch (m+1))
        (hzt : (P t).Support z) (hzi : (P i).Support z) (he : X.d m z = 0) :
        B z - A i z = F t i z := by
      have hz : ((P t).inter (P i)).Support z := fun x hx => ⟨hzt x hx,hzi x hx⟩
      rw [hB i hi z hz he]
      change A i z + F t i z - A i z = F t i z
      abel
    have diag (z : X.Ch (m+1)) (hzt : (P t).Support z) (he : X.d m z = 0) :
        F t t z = 0 := by
      have h := triple t hmem t hmem t hmem z hzt hzt hzt he
      exact (add_left_cancel ((add_zero _).trans h)).symm
    let C := fun i => if i = t then B else A i
    have ct : C t = B := ite_eq_left (rfl : t = t)
    have cold (i : α) (hi : i ∈ S) : C i = A i :=
      ite_eq_right (show i ≠ t from fun e => ht (e ▸ hi))
    refine ⟨C, ?_⟩
    intro i hi j hj z hzi hzj he
    rcases Finset.mem_insert.mp hi with ei|hi
    · subst i
      rcases Finset.mem_insert.mp hj with ej|hj
      · subst j
        rw [sub_self,diag z hzi he]
      · rw [ct,cold j hj]
        exact diff j hj z hzi hzj he
    rcases Finset.mem_insert.mp hj with ej|hj
    · subst j
      have hsum : F t i z + F i t z = 0 :=
        (triple t hmem i (s hi) t hmem z hzj hzi hzj he).symm.trans (diag z hzj he)
      rw [cold i hi,ct,← neg_sub, diff i hi z hzj hzi he]
      exact (eq_neg_of_add_eq_zero_right hsum).symm
    rw [cold i hi,cold j hj]
    exact hA i hi j hj z hzi hzj he

end HTNegative.Reverse
