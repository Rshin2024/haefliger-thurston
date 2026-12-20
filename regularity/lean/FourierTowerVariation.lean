import FourierTowerStep
/-!
# Retaining order-one variation between two evaluated fields

The two auxiliary comparisons use only zero-padded formal generators,
so no extra hypothesis on the raw maps occurs in this estimate.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Variation
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Upgrade
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
  {s : Schedule ι H n} {x y : F ι H n}

def compareCost (s : Schedule ι H n) (k : ℕ) :=
  Upgrade.price ι 1 (nominal H.val (order n 1+2))
    (s.flowBound (k+1) 2+s.flowBound (k+1) 2) (2*s.bound (k+1))
    (2*Upgrade.tail (auxiliary s k 1) (2^k))

def firstCost (s : Schedule ι H n) (k : ℕ) :=
  derivativeCost ι (n+2) 1 * s.bound (k+1) * H.val^(Fintype.card ι+1)

def comparison (s : Schedule ι H n) (k : ℕ) :=
  s.R^Upgrade.power ι n k 1 + compareCost s k + s.R^Upgrade.power ι n k 1

def whole (s : Schedule ι H n) (k : ℕ) :=
  (s.R^Upgrade.power ι n k 1 + firstCost s k) + 2*comparison s k

lemma cost (ι : Type) [Fintype ι] [DecidableEq ι] (n k : ℕ) :
    Cost (params ι n) (fun p => whole p.2 k) := by
  let s := params ι n
  have t := (Cost.const s (by norm_num : (0:ℝ) ≤ 2))
  have a := (Cost.allowance s).pow (Upgrade.power ι n k 1)
  have d := (Cost.allowance s).pow (exponent ι n ^ (k+1))
  have h := size_cost ι n (k+1) 2
  have e := Upgrade.price_cost 1 ((Cost.radius s).nominal (order n 1+2)) (h.add h)
    (t.mul d) (tail_cost ι n k 1)
  have v := ((Cost.const s (cost_nn ι (n+2) 1)).mul d).mul ((Cost.radius s).pow (Fintype.card ι+1))
  exact (a.add v).add (t.mul ((a.add e).add a))

def power (ι : Type) [Fintype ι] [DecidableEq ι] (n k : ℕ) :=
  (cost ι n k).bound.choose + Upgrade.power ι n k 1

lemma price_bound (s : Schedule ι H n) (k : ℕ) : whole s k ≤ s.R^power ι n k :=
  ((cost ι n k).bound.choose_spec ⟨H,s⟩).trans
    (pow_le_pow_right₀ (by change 1≤s.R;linarith [s.limits.large]) (Nat.le_add_right _ _))

lemma compare_nn (s : Schedule ι H n) (k : ℕ) : 0 ≤ compareCost s k := by
  have a := s.flowBound_nn (k+1) 2
  have b := s.nn (k+1)
  have c := tail_nn (auxiliary s k 1) (2^k)
  have d := nom_one H.property (show 2≤order n 1+2 by omega)
  unfold compareCost Upgrade.price Upgrade.factor number Torus.slope
  dsimp only
  positivity

lemma first_nn (s : Schedule ι H n) (k : ℕ) : 0 ≤ firstCost s k := by
  have a := cost_nn ι (n+2) 1
  have b := s.nn (k+1)
  have c := H.property
  unfold firstCost;positivity

lemma control (s : Schedule ι H n) (k : ℕ) :
    s.R^Upgrade.power ι n k 1 + firstCost s k ≤ s.R^power ι n k ∧
    2*comparison s k ≤ s.R^power ι n k := by
  have h := price_bound s k
  have hr := s.limits.large
  have a : 0≤s.R^Upgrade.power ι n k 1 := by positivity
  have b := compare_nn s k
  have c := first_nn s k
  unfold whole comparison at *
  constructor <;> linarith

lemma pay (h : s.t*s.R^power ι n k ≤ 1) : s.t*s.R^Upgrade.power ι n k 1 ≤ 1 :=
  Upgrade.relax (s:=s) (Nat.le_add_left _ _) h

theorem flow_close [Nonempty ι] (h : s.t*s.R^power ι n k ≤ 1) (u : s.Pair (k+1) x y) :
    Rapid.Size (action (flow s.t x)-action (flow s.t y)) 1 (s.t^(n+2)*compareCost s k) := by
  have e := pay h
  have he := affordable e
  have ha : s.t*s.R^clockPower ι n k 1 ≤ 1 :=
    Upgrade.relax (s:=s) (by unfold Upgrade.power;omega) e
  have hd := auxiliary_live ha
  let d := auxiliary s k 1
  have hx := d.link_mono (Nat.zero_le (2^k)) (hd.flow_link le_rfl u.left)
  have hy := d.link_mono (Nat.zero_le (2^k)) (hd.flow_link le_rfl u.right)
  have hl := (Stage.regular s.t x).stable_one (Stage.regular s.t y)
    ((effective u.right).gentle_lip s.pos s.unit (s.nn _) H.property (by omega) (s.gentle he)) u.near
  have hc : Near (s.t^(n+2)*(2*s.bound (k+1))) (action (flow s.t x)) (action (flow s.t y)) := by
    rw [action_flow,action_flow];exact hl.mono (le_of_eq (by ring))
  have hq : d.t^(order n 1+2)=(s.t^(n+2))^(1+1:ℕ) := by
    unfold d;rw [hd.time,order_eq,pow_mul]
  exact Upgrade.compare (τ:=s.t^(n+2)) (C:=2*s.bound (k+1)) hx hy
    (pow_pos s.pos _) (pow_le_one₀ s.pos.le s.unit) hq
    (s.generated_high he u.left 2) (s.generated_high he u.right 2) hc

end HaefligerThurston.Fourier.Tower.Variation
