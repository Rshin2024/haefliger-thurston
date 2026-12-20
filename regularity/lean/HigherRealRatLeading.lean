import HigherRealRatTaylor
import HopfLeading

/-! The tangent bracket calculation for any normalized product law. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Hopf

variable {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

lemma prod_split (l : U × V →ₗ[ℚ] ℚ) (x : U) (y : V) :
    l (x,y) = (l.comp (LinearMap.inl ℚ U V)) x + (l.comp (LinearMap.inr ℚ U V)) y := by
  change l (x,y) = l (x,0) + l (0,y)
  rw [← map_add];simp

lemma IsMap.pair {T : Type} [AddCommGroup T] [Module ℚ T]
    {f : T → U} {g : T → V} (h : IsMap f) (k : IsMap g) :
    IsMap (fun t => (f t,g t)) := by
  intro l; simp only [prod_split l]; exact (h _).add (k _)

lemma Jet.pair {v : ℚ → U} {w : ℚ → V} {x y : U} {a b : V}
    (h : Jet v x y) (k : Jet w a b) : Jet (fun t => (v t,w t)) (x,a) (y,b) := by
  refine ⟨h.poly.pair k.poly,Prod.ext h.zero k.zero,?_,?_⟩
  · intro l; simp only [prod_split l,coeff_add,h.c₁,k.c₁]
  · intro l; simp only [prod_split l,coeff_add,h.c₂,k.c₂]

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]

lemma coeff_quad (c : ℚ) :
    coeff 1 (fun t => t*(t*c)) = 0 ∧ coeff 2 (fun t => t*(t*c)) = c := by
  have h : Poly (fun t : ℚ => t) := Poly.lin LinearMap.id
  have he : coeff 1 (fun t => t) = 1 := by simpa using coeff_line 1
  rw [coeff_mul₁ h (h.mul (Poly.const c)),coeff_mul₂ h (h.mul (Poly.const c))]
  simp only [coeff_line,he,zero_mul,mul_zero,one_mul,add_zero,zero_add,true_and]

lemma Jet.bracket {v w : ℚ → L} {x y a b : L} (h : Jet v x y) (k : Jet w a b) :
    Jet (fun t => ⁅v t,w t⁆) 0 ⁅x,a⁆ := by
  have he (l : L →ₗ[ℚ] ℚ) : Poly (fun z : L × L => l ⁅z.1,z.2⁆) :=
    ((IsMap.lin (LinearMap.fst ℚ L L)).bracket (IsMap.lin (LinearMap.snd ℚ L L))) l
  refine ⟨h.poly.bracket k.poly,by rw [h.zero,zero_lie],?_,?_⟩
  · intro l
    have ht := (h.pair k).coeff₁ (he l)
    simp only [first,Prod.smul_fst,Prod.smul_snd,smul_lie,lie_smul,map_smul,smul_eq_mul,
      (coeff_quad _).1] at ht
    rw [map_zero];exact ht
  · intro l
    have ht := (h.pair k).coeff₂ (he l)
    simp only [first,second,Prod.smul_fst,Prod.smul_snd,smul_lie,lie_smul,map_smul,
      smul_eq_mul,(coeff_quad _).1,(coeff_quad _).2,zero_add] at ht
    exact ht

def leading (x y : L) : Term → L
  | .first => x
  | .second => y
  | .bracket _ _ => 0

omit [FiniteDimensional ℚ L] in
lemma leading_pair (x y : L) (u v : Term) :
    ⁅leading x y u,leading x y v⁆ = quadraticPair u v • ⁅x,y⁆ := by
  cases u <;> cases v <;> simp [leading,quadraticPair,lie_skew y x]

lemma term_jet (x y : L) (u : Term) : ∃ b : L,
    Jet (fun t => u.eval (t • x) (t • y)) (leading x y u) b := by
  induction u with
  | first => exact ⟨_,Jet.line _⟩
  | second => exact ⟨_,Jet.line _⟩
  | bracket _ _ i j => exact ⟨_,i.choose_spec.bracket j.choose_spec⟩

lemma correction_jet (x y : L) (ts : Terms) :
    Jet (fun t => correction (t • x) (t • y) ts) 0 (quadratic ts • ⁅x,y⁆) := by
  induction ts with
  | nil => rw [quadratic,zero_smul]; exact Jet.nil
  | cons u ts ih =>
    obtain ⟨c,a,b⟩ := u
    have ht := ((((term_jet x y a).choose_spec).bracket
      (term_jet x y b).choose_spec).smul c).add ih
    rw [smul_zero,zero_add,leading_pair,← mul_smul,← add_smul] at ht
    exact ht

lemma law_jet {ts : Terms} (ht : Normalized ts) (x y : L) :
    Jet (fun t => law ts (t • x) (t • y)) (x+y) ((1/2:ℚ) • ⁅x,y⁆) := by
  have he := ((Jet.line x).add (Jet.line y)).add (correction_jet x y ts)
  rw [add_zero,zero_add,zero_add,show quadratic ts = _ from ht] at he
  exact he

lemma second_antisym {ts : Terms} (ht : Normalized ts) (x y : L)
    {f : L → ℚ} (h : Poly f) :
    coeff 2 (fun t => f (law ts (t • x) (t • y))) -
    coeff 2 (fun t => f (law ts (t • y) (t • x))) = first f ⁅x,y⁆ := by
  rw [(law_jet ht x y).coeff₂ h,(law_jet ht y x).coeff₂ h,add_comm y x,first_smul h,
    first_smul h,show ⁅y,x⁆ = (-1:ℚ) • ⁅x,y⁆ by simp [lie_skew], first_smul h]
  ring

end HaefligerThurston.RationalCE
