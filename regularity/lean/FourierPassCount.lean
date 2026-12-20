import FourierPassEnvelope
/-!
# The counting exponents of the preliminary presentation are independent of precision
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

variable [DecidableEq ι]

namespace Route
variable {d : TorusJets.Schedule b q} (u : Route d P)

def price := (2*Prelim.ratio q 1 u.deck.budget+1)^q * 2^(q+1)
def coefficient := 2*u.price
def number := 2*(q+1)*u.price+1

lemma unit_cost {L M : ℕ} (e : L≤M) :
    Prelim.Run.cost u.deck L M ≤ u.price*(1+M)^(q+1) := by
  rw [Prelim.Run.cost,price,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma length {L M : ℕ} (e : L≤M) :
    Prelim.Run.cost u.deck L M + Prelim.Run.cost u.deck L M ≤ u.coefficient*(1+M)^(q+1) := by
  rw [coefficient,show 2*u.price=u.price+u.price by omega,add_mul]
  exact Nat.add_le_add (u.unit_cost e) (u.unit_cost e)

lemma size {L M : ℕ} (e : L≤M) {F : Finset (Actual ι × Actual ι)}
    (h : F.card ≤ (q+1)*Prelim.Run.cost u.deck L M) :
    (Prelim.graph F).points.card ≤ u.number*(2+M)^(q+1) := by
  apply (Prelim.graph_count F).trans
  rw [number,add_mul,one_mul]
  have a := (u.unit_cost e).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega : 1+M ≤ 2+M) _))
  have hb := Nat.mul_le_mul_left 2 (h.trans (Nat.mul_le_mul_left _ a))
  rw [←mul_assoc,←mul_assoc] at hb
  exact Nat.add_le_add hb (Nat.one_le_pow _ _ (by omega))

end Route

open Wall.Tuples.Paired
variable [Nonempty ι] {α : Bootstrap.Parameters} {Q₀ : Round.Plan ι α}
    {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}

structure Counts (u : Route S Q₀.precision) : Prop where
  chain : Q₀.d+1 ≤ Q₀.count
  graph : Q₀.d+1 ≤ Q₀.graph
  coef : (u.coefficient:ℝ) ≤ Q₀.coef
  size : (u.number:ℝ) ≤ Q₀.size

lemma Counts.length (c : Counts u) {L M : ℕ} (e : L≤M) :
    ((Prelim.Run.cost u.deck L M + Prelim.Run.cost u.deck L M:ℕ):ℝ) ≤
      Q₀.coef*(1+M:ℝ)^Q₀.count := by
  apply (Nat.cast_le.mpr (u.length e)).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul c.coef (pow_le_pow_right₀
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) c.chain) (by positivity) Q₀.positive

lemma Counts.card (c : Counts u) {L M : ℕ} (e : L≤M) {F : Finset (Actual ι × Actual ι)}
    (h : F.card ≤ (Q₀.d+1)*Prelim.Run.cost u.deck L M) :
    ((Prelim.graph F).points.card:ℝ) ≤ Q₀.size*(2+M:ℝ)^Q₀.graph := by
  apply (Nat.cast_le.mpr (u.size e h)).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul c.size (pow_le_pow_right₀
    (by linarith [Nat.cast_nonneg (α:=ℝ) M]) c.graph) (by positivity) (by linarith [Q₀.two_power])

end HaefligerThurston.Fourier.Tower.Pass
