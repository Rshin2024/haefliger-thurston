import KoszulCE

/-! A CE recursion on the separated first-copy coefficients. -/
noncomputable section
namespace HaefligerThurston.Koszul
open ExteriorAlgebra MvPolynomial TensorProduct
variable {R L I W : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup W] [Module R W] [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
lemma sm {x y : Complex R L I W} {n : ℕ} (h : x ∈ degreeLT R L I W n) (k : y ∈ degreeLT R L I W n) :
    x-y ∈ degreeLT R L I W n :=
  Submodule.sub_mem (R:=R) (M:=Complex R L I W) (degreeLT R L I W n) h k
omit [DecidableEq I] [Fintype I] in
lemma reord (a b c d : Complex R L I W) :
    a+b-(c+d)=a-c+(b-d) := by abel
omit [DecidableEq I] [Fintype I] in
lemma scale_sub (a:R) (x y: Complex R L I W) : a • x - a • y = a • (x-y) := by
   exact (smul_sub a x y).symm


/-- In the application, f(x) is evaluation in the current parameter at
the first slot after choosing the origin. A is the action on exterior
slots, B on the other coefficient slots, and matrix j i is the linear
map sending the j-th vector component to the i-th one. -/
structure Formula (C : Coordinates R L I) (W : Type) [AddCommGroup W] [Module R W] where
  d : Module.End R (Complex R L I W)
  sq : ∀ z, d (d z) = 0
  f : L → I → MvPolynomial I R
  constant : ∀ x i, constantCoeff (f x i) = C.u i x
  A : L → E R L → E R L
  B : L → W → W
  matrix : I → I → W → W
  unit : ∀ r : R, ∀ p w, d (entry (algebraMap R _ r) p w) = 0
  cons : ∀ x v p w,
    d (entry (ι R x * v) p w) =
      (∑ i, entry v (op (f x i) (X i * p)) w)
      - (∑ i, ∑ j, entry v (op (pderiv j (f x i)) p) (matrix j i w))
      + entry (A x v) p w + entry v p (B x w)
      - left I W x (d (entry v p w))

namespace Formula
variable {C : Coordinates R L I} (F : Formula C W)

lemma D_unit (C : Coordinates R L I) (r : R) (p : MvPolynomial I R) (w : W) :
    C.D W (entry (algebraMap R _ r) p w) = 0 := by
  have e (i : I) : C.low i (algebraMap R _ r) = 0 := by
    rw [show algebraMap R (E R L) r = r • (1:E R L) by rw [Algebra.smul_def,mul_one]]
    rw [map_smul,C.low_one,smul_zero]
  simp only [Coordinates.D,entry,map_tmul,Coordinates.d,LinearMap.sum_apply,Coordinates.delta,
    e,zero_tmul,Finset.sum_const_zero]

lemma difference (x : L) (v : E R L) (p : MvPolynomial I R) (w : W) :
    F.d (entry (ι R x * v) p w) - C.D W (entry (ι R x * v) p w) =
      (∑ i, entry v (op (F.f x i) (X i * p) - constantCoeff (F.f x i) • (X i * p)) w) -
      (∑ i, ∑ j, entry v (op (pderiv j (F.f x i)) p) (F.matrix j i w))
      + entry (F.A x v) p w + entry v p (F.B x w)
      - left I W x (F.d (entry v p w) - C.D W (entry v p w)) := by
  have sub (a b : MvPolynomial I R) :
      entry v (a-b) w = entry v a w - entry v b w := by
    rw [entry,tmul_sub,sub_tmul];rfl
  rw [F.cons,delta_cons,map_sub]
  simp_rw [F.constant, sub]
  have e := Finset.sum_sub_distrib (s:=Finset.univ)
    (fun i => entry v (op (F.f x i) (X i*p)) w)
    (fun i => entry v (C.u i x • (X i*p)) w)
  rw [e]
  abel

lemma order_entry (v : E R L) (p : MvPolynomial I R) (w : W) {n : ℕ}
    (hp : p ∈ polyLT R I n) :
    F.d (entry v p w) - C.D W (entry v p w) ∈ degreeLT R L I W n := by
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [F.unit, D_unit]
    exact sm (Submodule.zero_mem _) (Submodule.zero_mem _)
  | add x y i j =>
    rw [entry_add_left,map_add,map_add,reord]
    exact Submodule.add_mem _ i j
  | ι_mul v x ih =>
    change F.d (entry (ι R x * v) p w) - _ ∈ _
    rw [F.difference]
    apply sm _ (left_preserves x ih)
    apply Submodule.add_mem _ _ (entry_mem _ _ hp)
    apply Submodule.add_mem _ _ (entry_mem _ _ hp)
    apply sm
    · exact Submodule.sum_mem _ (fun i _ => entry_mem _ _ (op_leading _ i hp))
    · exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _
        (fun j _ => entry_mem _ _ (op_order _ hp)))

def lower : Perturbation C W where
  d := F.d
  square := F.sq
  order := by
    intro n z hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v,l,w,hl,rfl⟩ := h
      exact F.order_entry v (symbol R l) w (Submodule.subset_span ⟨l,hl,rfl⟩)
    | zero => rw [map_zero,map_zero];exact sm (Submodule.zero_mem _) (Submodule.zero_mem _)
    | add _ _ _ _ h k => rw [map_add,map_add,reord];exact Submodule.add_mem _ h k
    | smul r _ _ h => rw [map_smul,map_smul,scale_sub];exact Submodule.smul_mem _ _ h

theorem reduction [Algebra ℚ R] {x : Complex R L I W} (hx : F.d x = 0) :
    ∃ y, x-F.d y ∈ C.bottom W := F.lower.reduce _ hx

end Formula
end HaefligerThurston.Koszul
