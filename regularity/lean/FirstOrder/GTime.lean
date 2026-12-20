import FirstOrder.Model

/-! # The two tags of the time differential for reduced arrays -/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools.Placement.Linear
open Finsupp (single liftAddHom liftAddHom_apply_single)

abbrev A (n : ℕ) (I : Type) := ℕ →₀ ((X n I).A × (X n I).A)

variable {n : ℕ} {I : Type} {k : ℕ}

def Size (i : ℕ) (T : Arr n I k) : Prop :=
  i = 0 ∨ ∀ s, Bound (T.val s) ((1/2:ℝ)^i)

def V (i : ℕ) : (X n I).A →+ A n I where
  toFun x := single i (x,0)
  map_zero' := Finsupp.single_zero _
  map_add' x y := by rw [← Finsupp.single_add]; simp

lemma V_apply (i : ℕ) (x : (X n I).A) (j : ℕ) :
    (V i x) j = if i = j then (x,0) else 0 := Finsupp.single_apply

def H (i : ℕ) : (X n I).A →+ A n I where
  toFun x := single i (0,x)
  map_zero' := Finsupp.single_zero _
  map_add' x y := by rw [← Finsupp.single_add]; simp

lemma H_apply (i : ℕ) (x : (X n I).A) (j : ℕ) :
    (H i x) j = if i = j then (0,x) else 0 := Finsupp.single_apply

def part (n : ℕ) (I : Type) (i : ℕ) : A n I →+ A n I where
  toFun a := single i (a i)
  map_zero' := Finsupp.single_zero _
  map_add' _ _ := Finsupp.single_add _ _ _

lemma part_apply (i : ℕ) (a : A n I) : part n I i a = single i (a i) := rfl

lemma part_V (j i : ℕ) (x : (X n I).A) :
    part n I j (V i x) = if j=i then V i x else 0 := by
  rw [part_apply,V_apply]
  by_cases h : j=i
  · subst j; simp only [ite_true]; rfl
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,Finsupp.single_zero]

lemma part_H (j i : ℕ) (x : (X n I).A) :
    part n I j (H i x) = if j=i then H i x else 0 := by
  rw [part_apply,H_apply]
  by_cases h : j=i
  · subst j; simp only [ite_true]; rfl
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,Finsupp.single_zero]

def dAt (n : ℕ) (I : Type) (i : ℕ) : (X n I).A × (X n I).A →+ A n I where
  toFun t := V i ((X n I).d t.1) + V i t.2 - V (i+1) t.2 - H i ((X n I).d t.2)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel

def d (n : ℕ) (I : Type) : A n I →+ A n I := liftAddHom (dAt n I)

lemma d_V (i : ℕ) (x : (X n I).A) :
    d n I (V i x) = V i ((X n I).d x) := by
  change d n I (single i (x,0)) = _
  rw [d,liftAddHom_apply_single]
  simp [dAt]

lemma d_H (i : ℕ) (x : (X n I).A) :
    d n I (H i x) = V i x - V (i+1) x - H i ((X n I).d x) := by
  change d n I (single i (0,x)) = _
  rw [d,liftAddHom_apply_single]
  simp [dAt]

def Item (p i r : ℕ) (a : A n I) : Prop :=
  r ≤ p+1 ∧ ((∃ T : Arr n I r, Size i T ∧ a = V i (Model.red (M := X n I) T)) ∨
    ∃ k, r = k+1 ∧ ∃ T : Arr n I k, Size (i+1) T ∧ a = H i (Model.red (M := X n I) T))

end HTFirst.Time
