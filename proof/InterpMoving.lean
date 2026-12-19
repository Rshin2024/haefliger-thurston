import InterpAnchor

/-! One simultaneous projection suffices for all the moving slots. -/
noncomputable section
namespace HaefligerThurston.Interpolation
open Matrix
variable {n B d : Type} [Fintype n] [Fintype B] [DecidableEq n] [Fintype d] [DecidableEq d]

def traceZero (d : Type) [Fintype d] : Set (Matrix d d ℝ) := { x | x.trace = 0 }

lemma distinguished_gen {κ A : Type} [Ring A] [Algebra ℝ A]
    (f : κ → A) (I : Set κ) :
    Submodule.span ℝ (distinguishedWordProducts f I) ≤
      (Algebra.adjoin ℝ (Set.range f)).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro a ⟨l,hi,rfl⟩
  clear hi
  change (l.map f).prod ∈ Algebra.adjoin ℝ (Set.range f)
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨x,rfl⟩) ih

omit [DecidableEq d] in
theorem moving_projection (ρ : Matrix d d ℝ → Arrays B n)
    (ht : ∀ x b, ρ xᵀ b = (ρ x b)ᵀ)
    (hv : ∀ b, ∀ v : n → ℝ, (∀ x : Matrix d d ℝ, x.trace = 0 → ρ x b *ᵥ v = 0) →
      ∀ x, ρ x b *ᵥ v = 0) :
    ∃ P ∈ Submodule.span ℝ (distinguishedWordProducts ρ (traceZero d)),
      ∀ b x, P b * ρ x b = ρ x b := by
  let U := Submodule.span ℝ (distinguishedWordProducts ρ (traceZero d))
  have mul : ∀ a ∈ U, ∀ b ∈ U, a*b ∈ U :=
    fun a ha b hb => (distinguished_span_mul ρ (traceZero d)
      (show a ∈ Algebra.adjoin ℝ (Set.range ρ) from distinguished_gen ρ (traceZero d) ha) b hb).1
  have incl (x : Matrix d d ℝ) (hx : x.trace = 0) : ρ x ∈ U :=
    Submodule.subset_span ⟨[x],⟨x,List.mem_singleton.mpr rfl,hx⟩,by simp⟩
  obtain ⟨P,hP,h⟩ := left_identity U mul
  refine ⟨P,hP,?_⟩
  intro b x
  let R := 1 - P b
  have kill (i : n) (y : Matrix d d ℝ) (hy : y.trace = 0) : ρ y b *ᵥ R i = 0 := by
    have hy' : yᵀ.trace = 0 := by rw [trace_transpose,hy]
    have hyt : (fun t => (ρ yᵀ t)ᵀ) ∈ U := by
      have e : (fun t => (ρ yᵀ t)ᵀ) = ρ y := by
        funext t; rw [ht, transpose_transpose]
      rw [e]; exact incl y hy
    have eq := congrFun (h (ρ yᵀ) (incl yᵀ hy') hyt) b
    change P b * ρ yᵀ b = ρ yᵀ b at eq
    rw [ht] at eq
    rw [←vecMul_transpose]
    change (R * (ρ y b)ᵀ) i = 0
    dsimp [R]
    rw [sub_mul,one_mul,eq,sub_self]; rfl
  have hz : R * ρ x b = 0 := by
    ext i j
    have he := hv b (R i) (kill i) xᵀ
    rw [ht,mulVec_transpose] at he
    exact congrFun he j
  change (1 - P b) * ρ x b = 0 at hz
  rw [sub_mul,one_mul,sub_eq_zero] at hz
  exact hz.symm

end HaefligerThurston.Interpolation
