import InterpProjection

/-! The two static hypotheses by finite real linear algebra. -/
noncomputable section
namespace HaefligerThurston.Interpolation
open Matrix
variable {n Γ B : Type} [Fintype n] [DecidableEq n] [Fintype B]

def kernel_space (S : Subalgebra ℝ (Matrix n n ℝ × ℝ)) :
    Submodule ℝ (Arrays Unit n) where
  carrier := {x | (x (), (0:ℝ)) ∈ S}
  zero_mem' := S.zero_mem
  add_mem' := by
    intro x y hx hy
    change (x (), (0:ℝ)) ∈ S at hx
    change (y (), (0:ℝ)) ∈ S at hy
    change (x () + y (), (0:ℝ)) ∈ S
    simpa only [Prod.mk_add_mk,add_zero] using S.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change (x (), (0:ℝ)) ∈ S at hx
    change (c • x (), (0:ℝ)) ∈ S
    exact scale_pair_zero hx c

theorem anchor_separation (f : Γ → Matrix n n ℝ) (χ : Γ → ℝ)
    (tr : Γ → Γ) (ht : ∀ x, f (tr x) = (f x)ᵀ) (hs : ∀ x, χ (tr x) = χ x)
    (hv : ∀ v : n → ℝ, (∀ x, f x *ᵥ v = χ x • v) → v = 0)
    (S : Subalgebra ℝ (Matrix n n ℝ × ℝ)) (hc : ∀ x, (f x, χ x) ∈ S) :
    ((0 : Matrix n n ℝ),(1:ℝ)) ∈ S := by
  let U := kernel_space S
  let D : Γ → Arrays Unit n := fun x _ => f x - χ x • 1
  have hd (x : Γ) : D x ∈ U := by
    have h := S.sub_mem (hc x) (S.smul_mem S.one_mem (χ x))
    change (f x,χ x) - χ x • ((1 : Matrix n n ℝ),(1:ℝ)) ∈ S at h
    change (f x - χ x • 1,(0:ℝ)) ∈ S
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,Prod.mk_sub_mk,sub_self] using h
  have ht' (x : Γ) : (fun b => (D x b)ᵀ) = D (tr x) := by
    funext; simp only [D,ht,hs,transpose_sub,transpose_smul,transpose_one]
  have mul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
    intro a ha b hb
    exact mul_pair_zero (S:=S) (a:=a ()) (b:=b ()) ha hb
  obtain ⟨P,hP,he⟩ := left_identity U mul
  let R := 1 - P ()
  have hz (x : Γ) : R * ((f x)ᵀ - χ x • 1) = 0 := by
    have hh : (fun b => (D (tr x) b)ᵀ) ∈ U := by rw [ht']; exact hd _
    have hy := congrFun (he (D (tr x)) (hd _) hh) ()
    change P () * (f (tr x) - χ (tr x) • 1) = (f (tr x) - χ (tr x) • 1) at hy
    rw [ht,hs] at hy
    dsimp [R]
    rw [sub_mul,one_mul,hy,sub_self]
  have hR : R = 0 := by
    ext i j
    have rowzero : R i = 0 := by
      apply hv
      intro x
      have hu : R i ᵥ* ((f x)ᵀ - χ x • 1) = 0 := by
        change (R * ((f x)ᵀ - χ x • 1)) i = 0
        rw [hz];rfl
      rw [vecMul_sub,vecMul_smul,vecMul_one,vecMul_transpose, sub_eq_zero] at hu
      exact hu
    exact congrFun rowzero j
  change (P (), (0:ℝ)) ∈ S at hP
  change 1 - P () = 0 at hR
  have hu : ((1:Matrix n n ℝ), (1:ℝ)) ∈ S := S.one_mem
  simpa only [Prod.mk_sub_mk,hR,sub_zero] using S.sub_mem hu hP

end HaefligerThurston.Interpolation
