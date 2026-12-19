import FourierPassPrice
/-!
# The whole finite list of pass clocks is affordable at sufficiently late time
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

variable [DecidableEq ι] {S : TorusJets.Schedule b q} {d : Demand}

namespace Part
variable (a : Part S s d)

def limit := max a.rmin (max (middle S s d) a.height)

structure Clock (a : Part S s d) (t : ℝ) : Prop where
  pos : 0<t
  small : t ≤ 1/4
  time : t≤a.δ
  mid : t*fee d.low (base S s) (overhead ι (order d.low (base S s))) ≤ 1
  single : t*fee a.k (entry S s) (overhead ι (order a.k (entry S s))) ≤ 1
  pair : t*fee a.k a.error (2*overhead ι (order a.k a.error)) ≤ 1

lemma cost_eventually (C : ℝ) : ∀ᶠ T : ℝ in atTop, exp (-T)*C ≤ 1 := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
  exact h.eventually_le_const (by rw [zero_mul];exact zero_lt_one)

lemma eventual : ∀ᶠ T : ℝ in atTop, a.Clock (exp (-T)) := by
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
      (by norm_num : (0:ℝ)<1/4),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const a.pos,
    cost_eventually (fee d.low (base S s) (overhead ι (order d.low (base S s)))),
    cost_eventually (fee a.k (entry S s) (overhead ι (order a.k (entry S s)))),
    cost_eventually (fee a.k a.error (2*overhead ι (order a.k a.error)))]
      with T h b c d e using ⟨exp_pos _,h,b,c,d,e⟩

lemma Clock.mono {a : Part S s d} (h : a.Clock t) (e : 0<H) (f : H≤t) :
    a.Clock H := by
  have pay (C : ℝ) (u : t*C≤1) : H*C≤1 := by
    by_cases w : 0≤C
    · exact (mul_le_mul_of_nonneg_right f w).trans u
    · exact (mul_nonpos_of_nonneg_of_nonpos e.le (le_of_not_ge w)).trans zero_le_one
  exact ⟨e,f.trans h.small,f.trans h.time,pay _ h.mid,pay _ h.single,pay _ h.pair⟩

end Part

namespace Route
variable (u : Route S P)

def ceiling := max (u.asks q).low ((Finset.range q).sup fun i => (u.part i).limit)

lemma initial_height : (u.asks q).low ≤ u.ceiling := le_max_left _ _

lemma tall (e : s<q) : (u.part s).limit ≤ u.ceiling :=
  (Finset.le_sup (f:=fun i => (u.part i).limit) (Finset.mem_range.mpr e)).trans (le_max_right _ _)

structure Clock (u : Route S P) (t : ℝ) : Prop where
  pos : 0<t
  small : t ≤ 1/4
  budget : ∀ s<q, (u.part s).Clock t

lemma eventual : ∀ᶠ T : ℝ in atTop, u.Clock (exp (-T)) := by
  have h : ∀ᶠ T : ℝ in atTop, ∀ i ∈ Finset.range q, (u.part i).Clock (exp (-T)) :=
    (Filter.eventually_all_finite (Finset.range q).finite_toSet).mpr (fun i _ => (u.part i).eventual)
  filter_upwards [h,Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
      (by norm_num : (0:ℝ)<1/4)] with T h d
  exact ⟨exp_pos _,d,fun s e => h _ (Finset.mem_range.mpr e)⟩

lemma Clock.mono {u : Route S P} (h : u.Clock t) (e : 0<H) (f : H≤t) :
    u.Clock H := ⟨e,f.trans h.small,fun i hi => (h.budget i hi).mono e f⟩

end Route

end HaefligerThurston.Fourier.Tower.Pass
