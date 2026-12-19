import FourierPassPlan
/-!
# High-order prices compose with a single exponent independent of order
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

structure Price where
  power : ℕ
  coef : ℕ→ℝ
  one : ∀ r, 1≤coef r

namespace Price

def start : Price := ⟨0,fun _ => 1,fun _ => le_rfl⟩

def val (p : Price) (t : ℝ) (M : ℕ→ℝ) : ℕ→ℝ :=
  high p.coef p.power t M

def push (ι : Type) [Fintype ι] (p : Price) : Price :=
  ⟨p.power,shift ι p.coef,fun r => (p.one r).trans (shift_ge _ p.one _)⟩

lemma push_val (ι : Type) [Fintype ι] (p : Price) (t : ℝ) (M : ℕ→ℝ) :
    (p.push ι).val t M = shift ι (p.val t M) := by
  funext r
  unfold val push shift high
  simp only [mul_assoc]

lemma large (p : Price) (ht : 0<t) (hu : t≤1) (hm : ∀ r, 1≤M r) (r : ℕ) :
    M r ≤ p.val t M r := by
  have h₀ := pow_pos ht p.power
  have h₁ : t^p.power ≤ 1 := pow_le_one₀ ht.le hu
  exact le_mul_of_one_le_left (zero_le_one.trans (hm _))
    (one_le_mul_of_one_le_of_one_le (p.one _) ((one_le_inv₀ h₀).mpr h₁))

lemma ge (p : Price) (ht : 0<t) (hu : t≤1) (hm : ∀ r, 1≤M r) (r : ℕ) :
    1 ≤ p.val t M r := (hm r).trans (p.large ht hu hm r)

end Price

variable [DecidableEq ι] {S : TorusJets.Schedule b q} {d : Demand}

namespace Part
variable (a : Part S s d)

def effect (p : Price) : Price :=
  ⟨amp S s*a.C+p.power,fun r => a.K r*p.coef r,
    fun _ => one_le_mul_of_one_le_of_one_le (a.one _) (p.one _)⟩

def middlePrice (p : Price) := a.effect (p.push ι)
def prior (p : Price) := (a.middlePrice p).push ι

lemma effect_val (p : Price) :
    (a.effect p).val t M = high a.K a.C (t^amp S s) (p.val t M) := by
  funext r
  unfold Price.val effect high
  dsimp only
  rw [pow_add,pow_mul,mul_inv]
  ring

lemma next_le (p : Price) (ht : 0<t) (hu : t≤1) (hm : ∀ r, 1≤M r) (r : ℕ) :
    p.val t M r ≤ (a.prior p).val t M r := by
  have h₀ := p.ge ht hu hm
  have h₂ : (p.push ι).val t M r ≤ (a.middlePrice p).val t M r := by
    rw [middlePrice,effect_val]
    exact (Price.mk _ _ a.one).large (pow_pos ht _) (pow_le_one₀ ht.le hu)
      ((p.push ι).ge ht hu hm) _
  have h₁ := shift_ge ι h₀ r
  rw [←Price.push_val] at h₁
  rw [prior,Price.push_val]
  exact h₁.trans (h₂.trans (shift_ge ι ((a.middlePrice p).ge ht hu hm) r))

end Part

namespace Route
variable (u : Route S P)

def charges (s : ℕ) : ℕ→Price
  | 0 => Price.start
  | n+1 => (u.part s).prior (charges (s+1) n)

def prices (s : ℕ) := u.charges s (q-s)

lemma advance (e : s<q) : u.prices s = (u.part s).prior (u.prices (s+1)) := by
  rw [prices,prices,show q-s=q-(s+1)+1 by omega,charges]

lemma decrease (ht : 0<t) (hu : t≤1) (hm : ∀ r, 1≤M r) (e : s<q) (r : ℕ) :
    (u.prices (s+1)).val t M r ≤ (u.prices s).val t M r := by
  rw [u.advance e];exact (u.part s).next_le _ ht hu hm _

lemma maximal (ht : 0<t) (hu : t≤1) (hm : ∀ r, 1≤M r) (e : s≤q) (r : ℕ) :
    (u.prices s).val t M r ≤ (u.prices 0).val t M r := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (u.decrease ht hu hm e r).trans (ih (by omega))

end Route

end HaefligerThurston.Fourier.Tower.Pass
