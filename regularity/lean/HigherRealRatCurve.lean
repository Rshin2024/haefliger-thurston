import HigherRealRatPoly

/-! Polynomial curves, their first two Taylor coefficients at zero,
and the decomposition of polynomial functions on a product. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Polynomial

variable {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

inductive Sep : (U × V → ℚ) → Prop where
  | prod {f : U → ℚ} {g : V → ℚ} : Poly f → Poly g → Sep (fun z => f z.1 * g z.2)
  | add {f g : U × V → ℚ} : Sep f → Sep g → Sep (fun z => f z + g z)

lemma Sep.mul {f g : U × V → ℚ} (h : Sep f) (k : Sep g) : Sep (fun z => f z * g z) := by
  induction h with
  | add _ _ i j =>
    simp only [add_mul]
    exact i.add j
  | prod hf hg =>
    induction k with
    | add _ _ i j =>
      simp only [mul_add]
      exact i.add j
    | prod hm hn =>
      convert Sep.prod (hf.mul hm) (hg.mul hn) using 1
      funext z; exact mul_mul_mul_comm _ _ _ _

lemma Poly.sep {f : U × V → ℚ} (h : Poly f) : Sep f := by
  induction h with
  | const c => simpa using (Sep.prod (U:=U) (V:=V) (Poly.const c) (Poly.const 1))
  | lin l =>
    have he : (l : U × V → ℚ) = fun z => l (z.1,0) * 1 + 1 * l (0,z.2) := by
      ext z; simp [← map_add]
    rw [he]
    exact (Sep.prod (Poly.lin (l.comp (LinearMap.inl ℚ U V))) (Poly.const 1)).add
      (Sep.prod (Poly.const 1) (Poly.lin (l.comp (LinearMap.inr ℚ U V))))
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

lemma Poly.apply_right {f : U × V → ℚ} (h : Poly f) (a : (V → ℚ) →ₗ[ℚ] ℚ) :
    Poly (fun x => a (fun y => f (x,y))) := by
  have hs := h.sep
  clear h
  induction hs with
  | @prod f g hf hg =>
    have he (x) : a (fun y => f x * g y) = f x * a g := map_smul a (f x) g
    simp only [he]
    exact hf.mul (Poly.const _)
  | @add f g _ _ i j =>
    have he (x) : a (fun y => f (x,y) + g (x,y)) =
        a (fun y => f (x,y)) + a (fun y => g (x,y)) :=
      map_add a (fun y => f (x,y)) (fun y => g (x,y))
    simp only [he]
    exact i.add j

def evalLine : ℚ[X] →ₗ[ℚ] (ℚ → ℚ) where
  toFun p t := p.eval t
  map_add' _ _ := funext fun _ => eval_add
  map_smul' c p := funext fun t => eval_smul c p t

lemma eval_inj : Function.Injective evalLine :=
  fun _ _ h => Polynomial.funext (congrFun h)

def readLine : (ℚ → ℚ) →ₗ[ℚ] ℚ[X] :=
  (evalLine.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr eval_inj)).choose

lemma read_eval (p : ℚ[X]) : readLine (evalLine p) = p :=
  DFunLike.congr_fun
    (evalLine.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr eval_inj)).choose_spec p

lemma Poly.read {f : ℚ → ℚ} (h : Poly f) : evalLine (readLine f) = f := by
  suffices ∃ p, evalLine p = f by
    obtain ⟨p,rfl⟩ := this
    rw [read_eval]
  induction h with
  | const c => exact ⟨C c,funext fun t => eval_C⟩
  | lin l =>
    refine ⟨C (l 1) * X,funext fun t => ?_⟩
    change eval t _ = l t
    rw [eval_mul,eval_C,eval_X,mul_comm]
    simpa using (map_smul l t (1:ℚ)).symm
  | add _ _ i j =>
    obtain ⟨p,rfl⟩ := i
    obtain ⟨q,rfl⟩ := j
    exact ⟨p+q,map_add _ _ _⟩
  | mul _ _ i j =>
    obtain ⟨p,rfl⟩ := i
    obtain ⟨q,rfl⟩ := j
    exact ⟨p*q,funext fun t => eval_mul⟩

lemma Poly.eval (p : ℚ[X]) : Poly (evalLine p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial n c =>
    have he : evalLine (monomial n c) = fun t => c * t^n := by
      ext t; exact eval_monomial
    rw [he]
    exact (Poly.const c).mul ((Poly.lin LinearMap.id).pow n)

def coeff (n : ℕ) : (ℚ → ℚ) →ₗ[ℚ] ℚ := (lcoeff ℚ n).comp readLine

lemma coeff_eval (p : ℚ[X]) (n : ℕ) : coeff n (evalLine p) = p.coeff n := by
  rw [coeff,LinearMap.comp_apply,read_eval];rfl

lemma coeff_const (c : ℚ) (n : ℕ) : coeff (n+1) (fun _ => c) = 0 := by
  rw [show (fun _ : ℚ => c) = evalLine (C c) from funext fun _ => eval_C.symm,coeff_eval]
  simp

lemma coeff_line (c : ℚ) : coeff 1 (fun t => t*c) = c := by
  rw [show (fun t : ℚ => t*c) = evalLine (C c * X) by
    funext t; change t*c = eval t (C c * X); rw [eval_mul,eval_C,eval_X,mul_comm],coeff_eval]
  simp

lemma coeff_mul₁ {f g : ℚ → ℚ} (h : Poly f) (k : Poly g) :
    coeff 1 (fun t => f t*g t) = coeff 1 f * g 0 + f 0 * coeff 1 g := by
  rw [← h.read,← k.read]
  generalize readLine f = p
  generalize readLine g = q
  rw [show (fun t => evalLine p t * evalLine q t) = evalLine (p*q) from
    funext fun _ => eval_mul.symm,coeff_eval,coeff_eval,coeff_eval,Polynomial.coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ,coeff_zero_eq_eval_zero,evalLine,add_comm]

lemma coeff_mul₂ {f g : ℚ → ℚ} (h : Poly f) (k : Poly g) :
    coeff 2 (fun t => f t*g t) = coeff 2 f * g 0 + coeff 1 f * coeff 1 g + f 0 * coeff 2 g := by
  rw [← h.read,← k.read]
  generalize readLine f = p
  generalize readLine g = q
  rw [show (fun t => evalLine p t * evalLine q t) = evalLine (p*q) from
    funext fun _ => eval_mul.symm,coeff_eval,coeff_eval,coeff_eval,coeff_eval,coeff_eval,
      Polynomial.coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ,coeff_zero_eq_eval_zero,evalLine,add_comm,add_left_comm]

end HaefligerThurston.RationalCE
