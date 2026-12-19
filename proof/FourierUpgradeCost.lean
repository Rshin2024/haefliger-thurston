import FourierAuxiliary
/-!
# Uniform exponent for spatial recovery

All auxiliary costs are polynomial in the original allowance. One
exponent, fixed before the radii and the clock, pays for the comparison
of precision (r+1)N and the order-r interpolation.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Upgrade
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι P : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N k r : ℕ}
    {G : Type} [Monoid G] {s : Schedule ι H n}
    {π : Projection ι G} {g : G} {raw : Set G}

abbrev Pack (ι : Type) [Fintype ι] (n : ℕ) := Σ H : Radius, Schedule ι H n

def params (ι : Type) [Fintype ι] (n : ℕ) : Parameters (Pack ι n) ι (n+2) :=
  scales ι n (fun p => p.2.t) (fun p => p.1.val) (fun p => p.2.h) (fun p => p.2.R)
    (fun p => p.2.sym) (fun p => p.2.limits)

omit [DecidableEq ι] in
lemma fee_cost {u : Parameters P ι N} {A : P → ℝ} (h : Cost u A) (r m : ℕ) :
    Cost u (fun p => Tame.fee r (A p) m) := by
  have a := Cost.const u (zero_le_one.trans (HaefligerThurston.Tame.chain_ge (r+1)))
  have b := Cost.const u (zero_le_one.trans (HaefligerThurston.Tame.cost_ge r))
  induction m with
  | zero => exact Cost.const u (le_refl _)
  | succ m ih =>
    exact ((a.mul b).mul (((ih.mul h).add (Cost.const u zero_le_one)).pow (r+1))).add ih

omit [DecidableEq ι] in
lemma factor_cost {u : Parameters P ι N} {L : P → ℝ} (h : Cost u L) (r : ℕ) :
    Cost u (fun p => factor ι (L p) r) := by
  have d := Cost.const u (Nat.cast_nonneg (Fintype.card ι))
  have a := d.mul (((Cost.const u (by norm_num : (0:ℝ) ≤ 3)).mul h).pow (Fintype.card ι))
  have b := (Cost.const u (by positivity : 0 ≤ 2*Real.pi)).mul (d.mul h)
  exact a.mul (((Cost.const u zero_le_one).add b).pow (r+1))

omit [DecidableEq ι] in
lemma price_cost {u : Parameters P ι N} {L A B D : P → ℝ} (r : ℕ)
    (l : Cost u L) (a : Cost u A) (b : Cost u B) (d : Cost u D) :
    Cost u (fun p => price ι r (L p) (A p) (B p) (D p)) := by
  have e := (factor_cost l r).mul (b.add d)
  exact ((Cost.const u (by positivity : 0 ≤ ((2:ℝ)*8^(r+1))^r)).mul
    (d.add (a.add e))).add e

lemma size_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :
    Cost (params ι n) (fun p => p.2.flowBound k r) := by
  let s := params ι n
  have b := (Cost.allowance s).pow (exponent ι n ^ k)
  exact (((Cost.const s (cost_nn ι (n+2) r)).mul (Cost.clock s)).mul b).mul
    ((Cost.radius s).pow (Fintype.card ι+r))

lemma word_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :
    Cost (params ι n) (fun p => p.2.wordBound k r p.2.R p.2.R) := by
  let s := params ι n
  have e : Cost s (fun p => max 3 (s.R p)) := by
    obtain ⟨j,hj⟩ := ((Cost.const s (by norm_num : (0:ℝ) ≤ 3)).add (Cost.allowance s)).bound
    refine ⟨fun p => le_max_of_le_left (by norm_num),j,fun p => ?_⟩
    exact (max_le (le_add_of_nonneg_right (s.posR p).le)
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3))).trans (hj p)
  exact (fee_cost e r (2^k)).mul ((Cost.allowance s).add (size_cost ι n k (r+1)))

lemma tail_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :
    Cost (params ι n) (fun p => 2*tail (auxiliary p.2 k r) (2^k)) := by
  let s := params ι n
  have a := ((Cost.allowance s).pow (auxPower ι n k r)).pow (exponent ι (order n r) ^ (2^k))
  exact (Cost.const s (by norm_num : (0:ℝ) ≤ 2)).mul
    (a.add (a.pow (uniform_tail ι (order n r)).choose))

lemma budget_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :
    Cost (params ι n) (fun p => budget p.2 k r (auxiliary p.2 k r) p.2.R p.2.R) := by
  let s := params ι n
  exact price_cost r ((Cost.radius s).nominal (order n r+2))
    ((word_cost ι n k r).add (size_cost ι n (k+1) (r+1)))
    ((Cost.allowance s).pow (exponent ι n ^ (k+1))) (tail_cost ι n k r)

def power (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :=
  (budget_cost ι n k r).bound.choose + clockPower ι n k r + exponent ι n ^ (k+2)

omit [DecidableEq ι] in
lemma relax {a b : ℕ} (e : a≤b) (hs : s.t*s.R^b ≤ 1) : s.t*s.R^a ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [s.limits.large]) e) s.pos.le).trans hs

lemma affordable (e : s.t*s.R^power ι n k r ≤ 1) : s.Live (k+1) :=
  relax (s:=s) (a:=exponent ι n^(k+2)) (by unfold power;omega) e

theorem accuracy [Nonempty ι] (e : s.t*s.R^power ι n k r ≤ 1) (u : Raw s π raw r)
    (p : s.Principal π (k+1) g) (w : s.Word π raw k g) :
    Rapid.Size (action (π.selected g)-omega (Stage.field s.t (π.sectionAt H n s.t g))) r
      (s.t^(n+2) * s.R^power ι n k r) := by
  have ha : s.t*s.R^clockPower ι n k r ≤ 1 := relax (s:=s) (by unfold power;omega) e
  have h := upgraded (affordable e) ha u p w
  apply h.mono le_rfl
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg s.pos.le _)
  have hh : budget s k r (auxiliary s k r) s.R s.R ≤ s.R^(budget_cost ι n k r).bound.choose :=
    (budget_cost ι n k r).bound.choose_spec ⟨H,s⟩
  exact hh.trans (pow_le_pow_right₀ (by linarith [s.limits.large]) (by unfold power;omega))

end HaefligerThurston.Fourier.Upgrade
