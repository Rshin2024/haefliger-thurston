import HigherRealRatCurve

/-! First- and second-order identities for polynomial curves through zero. -/

noncomputable section
namespace HaefligerThurston.RationalCE

variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma coeff_add (n : ℕ) (f g : ℚ → ℚ) :
    coeff n (fun t => f t + g t) = coeff n f + coeff n g :=
  map_add _ _ _

lemma coeff_smul (n : ℕ) (c : ℚ) (f : ℚ → ℚ) :
    coeff n (fun t => c * f t) = c * coeff n f := map_smul (coeff n) c f
lemma coeff_mul_const (n : ℕ) (f : ℚ → ℚ) (c : ℚ) :
    coeff n (fun t => f t * c) = coeff n f * c := by
  rw [mul_comm _ c,← coeff_smul]
  exact congrArg _ (funext fun _ => mul_comm _ _)

lemma coeff₂_line (c : ℚ) : coeff 2 (fun t => t*c) = 0 := by
  open Polynomial in
    rw [show (fun t : ℚ => t*c) = evalLine (C c * X) by
      funext t; change t*c = eval t (C c * X); rw [eval_mul,eval_C,eval_X,mul_comm],coeff_eval]
  simp

lemma mixed {f : ℚ × ℚ → ℚ} (hf : Poly f) :
    coeff 2 (fun t => f (t,t)) = coeff 2 (fun t => f (t,0)) +
      coeff 1 (fun s => coeff 1 (fun t => f (s,t))) + coeff 2 (fun t => f (0,t)) := by
  have hs := hf.sep
  clear hf
  induction hs with
  | @prod f g h k =>
    rw [coeff_mul₂ h k,coeff_mul_const 2 f (g 0),coeff_smul 2 (f 0) g]
    have he : (fun s => coeff 1 (fun t => f s * g t)) = (fun s => f s * coeff 1 g) :=
      funext fun s => coeff_smul 1 (f s) g
    rw [he,coeff_mul_const 1 f (coeff 1 g)]
  | add _ _ i j =>
    simp only [coeff_add,i,j]
    abel

lemma line_poly (x : V) : IsMap (fun t : ℚ => t • x) :=
  (IsMap.const x).smul (Poly.lin LinearMap.id)

def first (f : V → ℚ) (x : V) := coeff 1 (fun t => f (t • x))
def second (f : V → ℚ) (x : V) := coeff 2 (fun t => f (t • x))

lemma first_mul {f g : V → ℚ} (h : Poly f) (k : Poly g) (x : V) :
    first (fun z => f z*g z) x = first f x * g 0 + f 0 * first g x := by
  rw [first, coeff_mul₁ (h.comp (line_poly x)) (k.comp (line_poly x)),zero_smul]
  rfl

lemma first_add {f : V → ℚ} (h : Poly f) (x y : V) :
    first f (x+y) = first f x + first f y := by
  induction h with
  | const c => simp only [first,coeff_const,add_zero]
  | lin l => simp only [first,map_smul,smul_eq_mul,coeff_line,map_add]
  | add _ _ i j => simp only [first,coeff_add] at *; abel_nf; rw [i,j];abel
  | mul a b i j =>
    rw [first_mul a b,first_mul a b,first_mul a b,i,j];ring

lemma first_smul {f : V → ℚ} (h : Poly f) (a : ℚ) (x : V) :
    first f (a • x) = a * first f x := by
  induction h with
  | const c => simp only [first,coeff_const,mul_zero]
  | lin l => simp only [first,map_smul,smul_eq_mul,coeff_line]
  | add _ _ i j => simp only [first,coeff_add] at *; rw [i,j,mul_add]
  | mul p q i j => rw [first_mul p q,first_mul p q,i,j];ring

structure Jet (v : ℚ → V) (x y : V) : Prop where
  poly : IsMap v
  zero : v 0 = 0
  c₁ : ∀ l : V →ₗ[ℚ] ℚ, coeff 1 (fun t => l (v t)) = l x
  c₂ : ∀ l : V →ₗ[ℚ] ℚ, coeff 2 (fun t => l (v t)) = l y

namespace Jet
variable {v w : ℚ → V} {x y a b : V}

lemma line (x : V) : Jet (fun t => t • x) x 0 := by
  refine ⟨line_poly x,zero_smul _ _,?_,?_⟩
  · intro l; simp only [map_smul,smul_eq_mul,coeff_line]
  · intro l; simp only [map_smul,smul_eq_mul,coeff₂_line,map_zero]

lemma nil : Jet (fun _ => 0) (0:V) 0 := by
  simpa only [smul_zero] using line (0:V)

lemma add (h : Jet v x y) (k : Jet w a b) : Jet (fun t => v t+w t) (x+a) (y+b) := by
  refine ⟨h.poly.add k.poly,by rw [h.zero,k.zero,zero_add],?_,?_⟩
  · intro l; simp only [map_add,coeff_add,h.c₁,k.c₁]
  · intro l; simp only [map_add,coeff_add,h.c₂,k.c₂]

lemma smul (h : Jet v x y) (c : ℚ) : Jet (fun t => c • v t) (c • x) (c • y) := by
  refine ⟨h.poly.smul (Poly.const c),by rw [h.zero,smul_zero],?_,?_⟩
  · intro l; simp only [map_smul,smul_eq_mul,coeff_smul,h.c₁]
  · intro l; simp only [map_smul,smul_eq_mul,coeff_smul,h.c₂]

lemma coeff₁ (h : Jet v x y) {f : V → ℚ} (hf : Poly f) :
    coeff 1 (fun t => f (v t)) = first f x := by
  induction hf with
  | const c => rfl
  | lin l => simp only [first,map_smul,smul_eq_mul,coeff_line,h.c₁]
  | add _ _ i j => rw [coeff_add,i,j]; simp only [first,coeff_add]
  | mul p q i j =>
    rw [coeff_mul₁ (p.comp h.poly) (q.comp h.poly),first_mul p q,i,j,h.zero]

lemma coeff₂ (h : Jet v x y) {f : V → ℚ} (hf : Poly f) :
    coeff 2 (fun t => f (v t)) = first f y + second f x := by
  induction hf with
  | const c => simp only [first,second,coeff_const,zero_add]
  | lin l => simp only [first,second,map_smul,smul_eq_mul,coeff_line,coeff₂_line,h.c₂,add_zero]
  | add _ _ i j =>
    rw [coeff_add,i,j]
    simp only [first,second,coeff_add]
    ring
  | mul p q i j =>
    rw [coeff_mul₂ (p.comp h.poly) (q.comp h.poly),i,j,h.coeff₁ p,h.coeff₁ q,
      h.zero,first_mul p q]
    unfold second
    rw [coeff_mul₂ (p.comp (line_poly x)) (q.comp (line_poly x)),
      zero_smul]
    unfold first;ring

end Jet
end HaefligerThurston.RationalCE
