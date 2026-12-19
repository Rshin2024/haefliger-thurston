import HigherRealTorusLocal

/-! Evaluating a coefficient and multiplying all coefficients by a
smooth periodic function. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Metric MvPolynomial WeightedCE

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : Frame ι} {J : Type} {S T : Set (Flat b)}
    {f : Fun ι} {x y : Global b J}

def test (n : ℤ) (i : ι) (m : Vars ι J →₀ ℕ) (z : Space ι) :
    Global b J →ₗ[ℚ] ℝ where
  toFun a := value z (coeff m ((Loop.terms (closed b J) a n).val i))
  map_add' _ _ := by simp only [map_add,Finsupp.add_apply,Submodule.coe_add,Pi.add_apply,coeff_add]
  map_smul' _ _ := by
    simp only [map_smul,Finsupp.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      coeff_smul,RingHom.id_apply]

lemma test_apply (n : ℤ) (i : ι) (m : Vars ι J →₀ ℕ) (z : Space ι) (x : Global b J) :
    test n i m z x = value z (coeff m ((Loop.terms (closed b J) x n).val i)) := rfl

lemma test_pure (n k : ℤ) (i : ι) (m : Vars ι J →₀ ℕ) (z : Space ι) (a : fields b J) :
    test n i m z (Loop.pure (closed b J) k a) =
      if n=k then value z (coeff m (a.val i)) else 0 := by
  rw [test_apply,Loop.terms_pure]
  split <;> simp

lemma test_ext (h : ∀ n i m z, test (b:=b) (J:=J) n i m z x = test (b:=b) (J:=J) n i m z y) : x = y := by
  apply (show Function.Injective (Loop.terms (closed b J)) from fun _ _ e => e)
  apply Finsupp.ext
  intro n
  apply Subtype.ext
  funext i;apply MvPolynomial.ext;intro m
  exact Subtype.ext (funext fun z => h n i m z)

lemma test_off (hx : x ∈ localSpace b J S) (n : ℤ) (i : ι) (m : Vars ι J →₀ ℕ)
    {z : Space ι} (hz : π b z ∉ S) : test n i m z x = 0 :=
  off ((site_iff _ _).mp (hx n) i m) hz

lemma local_of_closed (hS : IsClosed S)
    (h : ∀ n i m z, π b z ∉ S → test n i m z x = 0) : x ∈ localSpace b J S := by
  intro n
  apply (site_iff _ _).mpr
  intro i m
  exact support_of_closed hS (h n i m)

def times (J : Type) (hf : Periodic b f.val) : fields b J →ₗ[ℚ] fields b J where
  toFun a := ⟨fun i => C f * a.val i,fun i => (Fixed.scalar hf).mul (a.property i)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun i => mul_smul_comm a (C f : A ι J) (x.val i))

def cut (J : Type) (hf : Periodic b f.val) : Global b J →ₗ[ℚ] Global b J :=
  Loop.map (closed b J) (times J hf)

lemma cut_graded (J : Type) (hf : Periodic b f.val) : (weight b J).Graded (cut J hf) :=
  Loop.map_graded _ _

lemma test_cut (hf : Periodic b f.val) (n : ℤ) (i : ι) (m : Vars ι J →₀ ℕ)
    (z : Space ι) (x : Global b J) : test n i m z (cut J hf x) = value z f * test n i m z x := by
  induction x using Loop.induction (closed b J) with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,map_add,i,j,mul_add]
  | one k a =>
    rw [cut,Loop.map_pure,test_pure,test_pure]
    split
    · change value z (coeff m (C f * a.val i)) = _
      rw [coeff_C_mul,map_mul]
    · rw [mul_zero]

lemma cut_local (hS : IsClosed S) (hf : Periodic b f.val)
    (hs : f ∈ support b S) (x : Global b J) : cut J hf x ∈ localSpace b J S := by
  apply local_of_closed hS
  intro n i m z hz
  rw [test_cut,show value z f = 0 from off hs hz,zero_mul]

lemma cut_fix (hf : Periodic b f.val) (h : ∀ z, π b z ∈ S → value z f = 1)
    (hx : x ∈ localSpace b J S) : cut J hf x = x := by
  apply test_ext (b:=b) (J:=J)
  intro n i m z
  rw [test_cut]
  by_cases hz : π b z ∈ S
  · rw [h z hz,one_mul]
  · rw [test_off hx _ _ _ hz,mul_zero]

lemma cut_zero (hf : Periodic b f.val) (h : ∀ z, π b z ∈ S → value z f = 0)
    (hx : x ∈ localSpace b J S) : cut J hf x = 0 := by
  apply test_ext (b:=b) (J:=J)
  intro n i m z
  rw [test_cut,map_zero]
  by_cases hz : π b z ∈ S
  · rw [h z hz,zero_mul]
  · rw [test_off hx _ _ _ hz,mul_zero]

lemma cut_split (hf : Periodic b f.val) (hS : IsClosed S) (hT : IsClosed T)
    (hs : ∀ z, π b z ∈ S → value z f = 1) (ht : ∀ z, π b z ∈ T → value z f = 0)
    (hx : x ∈ localSpace b J (S ∪ T)) :
    cut J hf x ∈ localSpace b J S ∧ x-cut J hf x ∈ localSpace b J T := by
  constructor
  · apply local_of_closed hS
    intro n i m z hz
    rw [test_cut]
    by_cases he : π b z ∈ T
    · rw [ht z he,zero_mul]
    · rw [test_off hx _ _ _ (fun h => h.elim hz he),mul_zero]
  · apply local_of_closed hT
    intro n i m z hz
    rw [map_sub,test_cut]
    by_cases he : π b z ∈ S
    · rw [hs z he,one_mul,sub_self]
    · rw [test_off hx _ _ _ (fun h => h.elim he hz),mul_zero,sub_zero]

end HaefligerThurston.TorusJets
