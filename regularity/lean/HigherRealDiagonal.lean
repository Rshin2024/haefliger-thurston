import HigherRealBaseAction

/-! Agreement of the anchor action with the ambient polynomial current,
plus the right Weyl operators from Cartan's formula. -/

noncomputable section
namespace HaefligerThurston.Pinned.Symbols
open Matrix Module MvPolynomial HigherReal

variable {R J A : Type} [CommRing A] [Fintype J] [DecidableEq R]
    {i k : ℕ} (τ : Option J → Aˣ) (μ : DualLabels J ≃ Fin k)

def infinitesimal (a b : R) (e : ℕ) :
    Derivation (Params A i) (Symbols R J A i k) (Symbols R J A i k) :=
  Basic.differential (parameters τ) a b e

lemma instant_X (a b : R) (e : ℕ) (l : FullLabel J i k) (t : R) :
    infinitesimal τ a b e (X (l,t)) =
      (Profile.parameter (parameters τ) ((fullShape J i k).owner l))^(e+1) •
      (if (fullShape J i k).std l then (if b=t then X (l,a) else 0)
       else (if a=t then -X (l,b) else 0)) :=
  Basic.diff_X _ _ _ _ _ _

lemma instant_baseVar (a b : R) (e : ℕ) (x : CoeffVar R J) :
    infinitesimal τ a b e (base μ (A:=A) (i:=i) (X x)) =
      base μ (A:=A) (anchor a b (X x)) := by
  rw [base_X,instant_X]
  rcases x with ⟨c,t⟩
  rcases c with c|(c|c)
  · change _ = base μ (A:=A) (anchor a b (X (y c t)))
    rw [anchor_y]
    by_cases h : b=t <;> simp [h,baseVar,baseLabel,fullShape,profile,Profile.parameter,y,base_X]
  · change _ = base μ (A:=A) (anchor a b (X (u c t)))
    rw [anchor_u]
    by_cases h : a=t <;> simp [h,baseVar,baseLabel,fullShape,profile,Profile.parameter,u,base_X]
  · change _ = base μ (A:=A) (anchor a b (X (m c t)))
    rw [anchor_m]
    by_cases h : a=t <;> simp [h,baseVar,baseLabel,fullShape,profile,Profile.parameter,m,base_X]

lemma instant_base (a b : R) (e : ℕ) (v : Coeff R J A) :
    infinitesimal τ a b e (base μ (A:=A) (i:=i) v) =
      base μ (A:=A) (anchor a b v) := by
  induction v using MvPolynomial.induction_on with
  | C c => rw [base_C,derivation_C,derivation_C,map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p x hp =>
    rw [map_mul,Derivation.leibniz,hp,instant_baseVar,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]

def twist (a b : R) (e : ℕ) : End A (Symbols R J A i k) :=
  (Basic.theta (parameters τ) a b e).restrictScalars A

lemma twist_apply (a b : R) (e : ℕ) (w : Symbols R J A i k) :
    twist τ a b e w = infinitesimal τ a b e w - (if a=b then w else 0) :=
  Basic.theta_apply _ _ _ _ _

lemma twist_mul (a b : R) (e : ℕ) (v w : Symbols R J A i k) :
    twist τ a b e (v*w) = infinitesimal τ a b e v * w + v * twist τ a b e w := by
  rw [twist_apply,Derivation.leibniz,twist_apply,smul_eq_mul,smul_eq_mul,
    mul_sub,←add_sub_assoc,mul_comm w (infinitesimal τ a b e v),add_comm (v * _) _]
  by_cases h : a=b <;> simp only [h,ite_true,ite_false,mul_zero]

def diagonal (a b : R) (e : ℕ) : End A (Symbols R J A i k) :=
  twist τ a b e + ∑ c, rightD μ b c * rightY a c

lemma diag_apply (a b : R) (e : ℕ) (w : Symbols R J A i k) :
    diagonal τ μ a b e w =
      twist τ a b e w + ∑ c, rightD μ b c (rightY a c w) := by
  simp only [diagonal,LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply]

lemma diag_ambient (a b : R) (e : ℕ) (w : Symbols R J A i k) :
    diagonal τ μ a b e w =
      Basic.theta (parameters τ) a b e w +
      ∑ c, Basic.deriv (fun d => μ (.inl d)) b c (Basic.coord a c w) := by
  rw [diag_apply]
  rfl

variable [Fintype R]

lemma diag_base (a b : R) (e : ℕ) (v : Coeff R J A) :
    diagonal τ μ a b e (base μ (A:=A) (i:=i) v) =
    base μ (A:=A) (Ops.rho τ (linear τ a b e) v) := by
  rw [diag_apply,twist_apply,instant_base,rho_formula,map_add,map_sub,map_sum]
  by_cases h : a=b <;> simp only [h,ite_true,ite_false,map_zero,base_rightD,base_rightY]

lemma diag_motion (a b : R) (e : ℕ) (f : Fin i → K R (τ none : A)) (v : Coeff R J A) :
    diagonal τ μ a b e (motion τ f * base μ (A:=A) v) =
      infinitesimal τ a b e (motion τ f) * base μ (A:=A) v +
      motion τ f * base μ (A:=A) (Ops.rho τ (linear τ a b e) v) := by
  rw [←diag_base,diag_apply,diag_apply,twist_mul,mul_add,Finset.mul_sum,add_assoc]
  simp only [rightY_mul,rightD_mul]

end HaefligerThurston.Pinned.Symbols
