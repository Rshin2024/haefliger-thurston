import FourierGaugeJoin
/-!
# A common schedule of bounds for a prescribed finite depth
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {u w : Point m → Lifts ι}

structure Rates where
  small : ℝ
  high : ℕ→ℝ
  pair : ℕ→ℝ
  joint : ℕ→ℕ→ℝ
  nn : 0≤small
  ha : ∀ r, 0≤high r
  pa : ∀ r, 0≤pair r
  ja : ∀ n r, 0≤joint n r

namespace Rates
variable (u : Rates)

def sectionCost (n r : ℕ) := affineCost n r (u.pair r)
def prismCost (n r : ℕ) := affineCost n r (u.joint n r + u.sectionCost n r)
def productCost (r : ℕ) := joinCost r (u.high (r+1)) (u.pair r)
def smoothCost (n r : ℕ) := joinCost r (u.high (r+1)) (u.joint n (r+1))

def grow : Rates where
  small := 3*u.small
  high r := max (u.high r) (Tower.cost r (u.high r) (u.high r))
  pair r := max (u.pair r) (u.productCost r)
  joint n r := max (max (u.joint n r) (u.smoothCost n r))
    (max (u.sectionCost n r) (u.prismCost n r))
  nn := mul_nonneg (by norm_num) u.nn
  ha _ := (u.ha _).trans (le_max_left _ _)
  pa _ := (u.pa _).trans (le_max_left _ _)
  ja _ _ := (u.ja _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

structure Le (u v : Rates) : Prop where
  low : u.small≤v.small
  high : ∀ r, u.high r ≤ v.high r
  pair : ∀ r, u.pair r ≤ v.pair r
  joint : ∀ n r, u.joint n r ≤ v.joint n r

lemma up : u.Le u.grow :=
  ⟨le_mul_of_one_le_left u.nn (by norm_num),fun _ => le_max_left _ _,
    fun _ => le_max_left _ _,fun _ _ => (le_max_left _ _).trans (le_max_left _ _)⟩

def atDepth : ℕ→Rates
  | 0 => u
  | k+1 => (atDepth k).grow

lemma small_depth (k : ℕ) : (u.atDepth k).small = 3^k*u.small := by
  induction k with
  | zero => simp [atDepth]
  | succ k ih =>
    change 3*(u.atDepth k).small = _
    rw [ih,pow_succ',mul_assoc]

lemma mono (e : j≤k) : (u.atDepth j).Le (u.atDepth k) := by
  induction k,e using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ => le_rfl,fun _ => le_rfl,fun _ _ => le_rfl⟩
  | succ k _ ih =>
    have g := (u.atDepth k).up
    exact ⟨ih.low.trans g.low,fun r => (ih.high r).trans (g.high r),
      fun r => (ih.pair r).trans (g.pair r),fun n r => (ih.joint n r).trans (g.joint n r)⟩

end Rates

def threshold (K : ℕ) : ℝ := (1/8)/3^K

lemma threshold_pos (K : ℕ) : 0<threshold K := by unfold threshold;positivity

structure Setup (ι : Type) [Fintype ι] where
  cutoff : ℕ
  sym : Set (Space ι)
  initial : Rates
  small : initial.small ≤ threshold cutoff
  scale : ℝ
  nonneg : 0 ≤ scale
  unit : scale ≤ 1

namespace Setup
variable (u : Setup ι)
def rates (k : ℕ) := u.initial.atDepth k

lemma live (h : k≤u.cutoff) : (u.rates k).small ≤ 1/8 := by
  apply (u.initial.mono h).low.trans
  rw [Rates.small_depth,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp u.small

end Setup

end HaefligerThurston.Fourier.Gauge
