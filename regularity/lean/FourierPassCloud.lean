import FourierPassClock
/-!
# Ordinary and paired vertex sets at all intermediate heights
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

variable [DecidableEq ι] {S : TorusJets.Schedule b q} {d : Demand}


namespace Route
variable (u : Route S P) (t : ℝ) (r₀ : ℕ) (M : ℕ→ℝ)

def inputs (s : ℕ) := cloud ι (u.asks s).low (t^base S s) r₀ ((u.prices s).val t M)
def near (s : ℕ) := pairs (u.inputs t r₀ M s) (t^(u.asks s).fine)
def inside (s : ℕ) := cloud ι (u.part s).k (t^entry S s) r₀
  (((u.prices (s+1)).push ι).val t M)
def prep (s : ℕ) := precise (u.inside t r₀ M s) (u.part s).k (t^(u.part s).error)
def mid (s : ℕ) := cloud ι (middle S s (u.asks s)) (t^amp S s) r₀
  (((u.part s).middlePrice (u.prices (s+1))).val t M)

variable {u t M r₀}

lemma advance_low (h : u.Clock t) (hm : ∀ r, 1≤M r) (e : s<q) :
    u.inputs t r₀ M (s+1) ⊆ u.inputs t r₀ M s :=
  cloud_mono (u.more _) (pow_le_pow_of_le_one h.pos.le (Row.simple h.small)
    (base_mono S (Nat.le_succ _))) (u.decrease h.pos (Row.simple h.small) hm e)

lemma advance_pair (h : u.Clock t) (hm : ∀ r, 1≤M r) (e : s<q) :
    u.near t r₀ M (s+1) ⊆ u.near t r₀ M s := by
  apply pairs_mono (advance_low h hm e)
  have ht := (u.part s).more_fine
  rw [u.next]
  exact pow_le_pow_of_le_one h.pos.le (Row.simple h.small) ht

lemma inputs_inside (h : u.Clock t) (hm : ∀ r, 1≤M r) :
    u.inputs t r₀ M (s+1) ⊆ u.inside t r₀ M s := by
  have ht := Row.simple h.small
  rw [inputs,inside,u.next,Price.push_val]
  have hh := (u.prices (s+1)).ge h.pos ht hm
  exact cloud_mono (u.part s).covers
    (pow_le_pow_of_le_one h.pos.le ht (by rw [base_next];omega)) (shift_ge _ hh)

lemma mid_inside (h : u.Clock t) (hm : ∀ r, 1≤M r) (e : s<q) :
    u.mid t r₀ M s ⊆ u.inputs t r₀ M s := by
  have ht := Row.simple h.small
  rw [mid,inputs,u.advance e,Part.prior,Price.push_val]
  exact cloud_mono ((Nat.le_succ _).trans (order_ge _ _))
    (pow_le_pow_of_le_one h.pos.le ht (Nat.le_add_right _ _))
    (shift_ge ι (((u.part s).middlePrice (u.prices (s+1))).ge h.pos ht hm))

lemma mid_pair (h : u.Clock t) (hm : ∀ r, 1≤M r) (e : s<q) :
    pairs (u.mid t r₀ M s) ((t^amp S s)^(u.asks s).fine) ⊆ u.near t r₀ M s := by
  apply pairs_mono (mid_inside h hm e)
  rw [←pow_mul]
  exact pow_le_pow_of_le_one h.pos.le (Row.simple h.small)
    (Nat.le_mul_of_pos_left _ (by unfold amp;omega))

lemma before (h : u.Clock t) (hm : ∀ r, 1≤M r) (e : s<q) :
    u.mid t r₀ M s ⊆ u.inputs t r₀ M 0 := by
  apply Set.Subset.trans (mid_inside h hm e)
  suffices m : ∀ j≤q, u.inputs t r₀ M j ⊆ u.inputs t r₀ M 0 from m s e.le
  intro j hj
  induction j with
  | zero => exact Set.Subset.rfl
  | succ j ih => exact (advance_low h hm hj).trans (ih (by omega))

end Route

end HaefligerThurston.Fourier.Tower.Pass
