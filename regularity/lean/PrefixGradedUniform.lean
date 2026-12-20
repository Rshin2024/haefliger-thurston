import PrefixGradedActual
/-!
# One exponent for all nominal radii, allowances and input lifts

The bounds are uniform at fixed dimension and precision. The precise
BCH and inverse Taylor operations in the conclusions are pointwise.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff

structure Range (t H h R : ℝ) : Prop where
  pos : 0<t
  unit : t≤1
  inner : 1≤h
  outer : h≤H
  allowance : H≤R
  large : 2≤R

variable {P ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {t H h R S : ℝ} {J : Jet ι} {g : Torus.Field ι}

def scales (ι : Type) [Fintype ι] (n : ℕ)
    (t H h R : P → ℝ) (sym : P → Set (Space ι)) (u : ∀ p, Range (t p) (H p) (h p) (R p)) :
    Parameters P ι (n+2) where
  t := t
  H := H
  h := h
  R := R
  sym := sym
  hN := by omega
  pos p := (u p).pos
  unit p := (u p).unit
  inner p := (u p).inner
  outer p := (u p).outer
  allowance p := (u p).allowance
  large p := (u p).large

omit [DecidableEq ι] in
lemma enlarge (ht : 0≤t) (e : R ≤ S) (u : Represents t H h R n J g) :
    Represents t H h S n J g :=
  ⟨u.toEffective.enlarge ht e,u.close.mono (mul_le_mul_of_nonneg_left e (pow_nonneg ht n))⟩

structure Pair (ι : Type) [Fintype ι] (n : ℕ) where
  t : ℝ
  H : ℝ
  h : ℝ
  R : ℝ
  range : Range t H h R
  J : Jet ι
  K : Jet ι
  g : Torus.Field ι
  j : Torus.Field ι
  left : Represents t H h R (n+2) J g
  right : Represents t H h R (n+2) K j

namespace Pair
def params (ι : Type) [Fintype ι] (n : ℕ) : Parameters (Pair ι n) ι (n+2) :=
  scales ι n Pair.t Pair.H Pair.h Pair.R (fun p => {v | ∀ a ∈ Ico 1 (n+2),
    Torus.Invariant v (p.J a) ∧ Torus.Invariant v (p.K a)}) Pair.range

omit [DecidableEq ι] in
lemma first (ι : Type) [Fintype ι] (n : ℕ) : Inputs (params ι n) Pair.J :=
  ⟨fun p => p.left.toEffective,fun _ a ha _ hv => (hv a ha).1⟩

omit [DecidableEq ι] in
lemma second (ι : Type) [Fintype ι] (n : ℕ) : Inputs (params ι n) K :=
  ⟨fun p => p.right.toEffective,fun _ a ha _ hv => (hv a ha).2⟩
end Pair

theorem uniform_product (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ b : ℕ, ∀ t H h R, Range t H h R → gentle ι (n+2) H t R →
      ∀ (J K : Jet ι) (g j : Torus.Field ι),
        Represents t H h R (n+2) J g → Represents t H h R (n+2) K j →
        Represents t H h (R^b) (n+2) (bch n J K) (g ∘ j) ∧
        ∀ v : Space ι, (∀ a ∈ Ico 1 (n+2), Torus.Invariant v (J a) ∧ Torus.Invariant v (K a)) →
          ∀ a, Torus.Invariant v (bch n J K a) := by
  obtain ⟨B,hB,h⟩ := actual_product (Pair.first ι n) (Pair.second ι n)
    (g:=Pair.g) (j:=Pair.j) Pair.left Pair.right
  obtain ⟨b,hb⟩ := hB.bound
  refine ⟨b,fun t H h₀ R u ht J K g j he hf => ?_⟩
  let p : Pair ι n := ⟨t,H,h₀,R,u,J,K,g,j,he,hf⟩
  exact ⟨enlarge u.pos.le (hb p) (h p ht),
    fun v hv a => product_symmetry (Pair.first ι n) (Pair.second ι n) p a v hv⟩

structure Start (ι : Type) [Fintype ι] (n : ℕ) where
  t : ℝ
  H : ℝ
  h : ℝ
  R : ℝ
  range : Range t H h R
  F : Torus.Field ι
  g : Torus.Field ι
  cube : Cube h F
  bound : ∀ i k, ‖modes F i k‖ ≤ R
  near : Near (t^(n+2)*R) g (id+t • F)

namespace Start
def params (ι : Type) [Fintype ι] (n : ℕ) : Parameters (Start ι n) ι (n+2) :=
  scales ι n Start.t Start.H Start.h Start.R (fun p => {v | Torus.Invariant v p.F}) Start.range

omit [DecidableEq ι] in
lemma seed (ι : Type) [Fintype ι] (n : ℕ) : Seed (params ι n) F :=
  ⟨cube,⟨_,Cost.allowance _,bound⟩,fun _ _ hv => hv⟩
end Start

theorem uniform_start (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ b : ℕ, ∀ t H h R, Range t H h R →
      ∀ (F g : Torus.Field ι), Cube h F → (∀ i k, ‖modes F i k‖ ≤ R) →
        Near (t^(n+2)*R) g (id+t • F) →
        Represents t H h (R^b) (n+2) (logAt n F) g ∧
        ∀ v : Space ι, Torus.Invariant v F → ∀ a, Torus.Invariant v (logAt n F a) := by
  obtain ⟨B,hB,h⟩ := initial (Start.seed ι n) (g:=Start.g) Start.near
  obtain ⟨b,hb⟩ := hB.bound
  refine ⟨b,fun t H h₀ R u F g hc hm he => ?_⟩
  let p : Start ι n := ⟨t,H,h₀,R,u,F,g,hc,hm,he⟩
  exact ⟨enlarge u.pos.le (hb p) (h p),
    fun v hv a => initial_symmetry (Start.seed ι n) p a v hv⟩

end HaefligerThurston.Prefix.Graded
