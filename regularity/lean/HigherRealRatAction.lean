import HigherRealRatLeading

/-!
# Right differentiation on polynomial functions

The proof uses only a polynomial law, associativity, and the normalized
quadratic term. Higher coefficients may be arbitrary.
-/

noncomputable section
namespace HaefligerThurston.RationalCE
open Hopf

variable {L M A : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [AddCommGroup A] [Module ℚ A] {ts : Terms}

def Acts (r : L →ₗ[ℚ] A →ₗ[ℚ] A) : Prop :=
  ∀ x y f, r x (r y f) - r y (r x f) = r ⁅x,y⁆ f

lemma law_zero (ts : Terms) (x : L) : law ts x 0 = x :=
  (law_add (lie_zero _) ts).trans (add_zero _)
lemma zero_law (ts : Terms) (x : L) : law ts 0 x = x :=
  (law_add (zero_lie _) ts).trans (zero_add _)

variable [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]

def left (ts : Terms) (x : L) : P L →ₗ[ℚ] P L :=
  change ((IsMap.const x).law IsMap.id ts)

lemma left_apply (ts : Terms) (x z : L) (f : P L) : (left ts x f).val z = f.val (law ts x z) := rfl

lemma left_zero (ts : Terms) (f : P L) : left ts 0 f = f := by
  ext z; rw [left_apply,zero_law]

lemma left_mul (ha : AssociativeOn ts L) (x y : L) (f : P L) :
    left ts y (left ts x f) = left ts (law ts x y) f := by
  ext z; rw [left_apply,left_apply,left_apply,ha]

lemma diff_poly (ts : Terms) (x : L) (f : P L) :
    Poly (fun z => coeff 1 (fun t => f.val (law ts z (t • x)))) := by
  have hx : IsMap (fun w : L × ℚ => w.2 • x) :=
    (IsMap.const _).smul (Poly.lin (LinearMap.snd ℚ L ℚ))
  exact ((regular f).comp ((IsMap.lin (LinearMap.fst ℚ L ℚ)).law hx ts)).apply_right _

def diff (ts : Terms) (x : L) : P L →ₗ[ℚ] P L where
  toFun f := ⟨_,diff_poly ts x f⟩
  map_add' f g := P_ext fun z => coeff_add 1
    (fun t => f.val (law ts z (t • x))) (fun t => g.val (law ts z (t • x)))
  map_smul' c f := P_ext fun z => coeff_smul 1 c (fun t => f.val (law ts z (t • x)))

def ρ (ts : Terms) : L →ₗ[ℚ] P L →ₗ[ℚ] P L where
  toFun := diff ts
  map_add' x y := LinearMap.ext fun f => P_ext fun z =>
    first_add (regular (left ts z f)) x y
  map_smul' c x := LinearMap.ext fun f => P_ext fun z =>
    first_smul (regular (left ts z f)) c x

lemma ρ_apply (ts : Terms) (x : L) (f : P L) (z : L) :
    (ρ ts x f).val z = coeff 1 (fun t => f.val (law ts z (t • x))) := rfl

lemma ρ_const (ts : Terms) (x : L) (c : ℚ) : ρ ts x (constant L c) = 0 :=
  P_ext fun _ => coeff_const c 0

lemma ρ_left (ha : AssociativeOn ts L) (g x : L) (f : P L) :
    ρ ts x (left ts g f) = left ts g (ρ ts x f) := by
  ext z
  unfold AssociativeOn at ha
  simp only [ρ_apply,left_apply,ha]

lemma ρ_map (ts : Terms) (u : L →ₗ⁅ℚ⁆ M) (x : L) (f : P M) :
    ρ ts x (change (IsMap.lin u.toLinearMap) f) =
      change (IsMap.lin u.toLinearMap) (ρ ts (u x) f) := by
  ext z
  change coeff 1 (fun t => f.val (u (law ts z (t • x)))) =
    coeff 1 (fun t => f.val (law ts (u z) (t • u x)))
  simp only [law_hom,map_smul]

lemma twice (ha : AssociativeOn ts L) (x y : L) (f : P L) (z : L) :
    coeff 2 (fun t => (left ts z f).val (law ts (t • x) (t • y))) =
      second (left ts z f).val x + (ρ ts x (ρ ts y f)).val z + second (left ts z f).val y := by
  have hx : IsMap (fun v : ℚ × ℚ => v.1 • x) :=
    (IsMap.const _).smul (Poly.lin (LinearMap.fst ℚ ℚ ℚ))
  have hy : IsMap (fun v : ℚ × ℚ => v.2 • y) :=
    (IsMap.const _).smul (Poly.lin (LinearMap.snd ℚ ℚ ℚ))
  have e := mixed ((regular (left ts z f)).comp (hx.law hy ts))
  simp only [zero_smul,law_zero,zero_law] at e
  unfold AssociativeOn at ha
  simp only [left_apply,second,ρ_apply,ha] at e ⊢
  exact e

theorem acts (ht : Normalized ts) (ha : AssociativeOn ts L) :
    Acts (ρ ts (L:=L)) := by
  intro x y f
  apply P_ext
  intro z
  have e := second_antisym ht x y (regular (left ts z f))
  rw [twice ha,twice ha] at e
  change (ρ ts x (ρ ts y f)).val z - (ρ ts y (ρ ts x f)).val z = first (left ts z f).val ⁅x,y⁆
  rw [← e];ring

end HaefligerThurston.RationalCE
