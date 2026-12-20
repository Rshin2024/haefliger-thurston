import FactorGNMaximum
import FactorGain

/-!
# Gagliardo–Nirenberg for compactly supported scalar functions

All ordered lists of directions up to order m form the finite family
for the adjacent-derivative argument. The conclusion includes the
endpoint exponents and allows zero bounds by continuity.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open Kernel MeasureTheory Real Filter
open scoped ContDiff Topology

abbrev Words (I : Type*) (m : ℕ) := {t : List I // t.length ≤ m}

lemma finite_words (I : Type*) [Finite I] (m : ℕ) : Finite (Words I m) := by
  let coding : Words I m → Σ n : Fin (m+1), Fin n.val → I :=
    fun t => ⟨⟨t.val.length,Nat.lt_succ_of_le t.property⟩,t.val.get⟩
  apply Finite.of_injective coding
  intro a b he
  have hh := congrArg (fun z : Σ n : Fin (m+1), Fin n.val → I => List.ofFn z.2) he
  exact Subtype.ext (by simpa only [coding,List.ofFn_get] using hh)

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ}

def derivativeFamily (m : ℕ) (e : I → X) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Family X (Words I m) m where
  ord t := t.val.length
  f t := derivatives (t.val.map e) f
  le t := t.property
  smooth _ := derivatives_cont hf _
  compact _ := derivatives_support hk _
  adjacent := by
    rintro ⟨t,ht⟩ h0 h1
    cases t with
    | nil => exact (Nat.lt_irrefl 0 h0).elim
    | cons v t =>
      change (v::t).length < m at h1
      refine ⟨⟨t,by simp only [List.length_cons] at *; omega⟩,
        ⟨v::v::t,Nat.le_of_lt_succ (Nat.succ_lt_succ h1)⟩,e v,?_,?_,?_,?_⟩
      all_goals first | rfl | intro x; rfl

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure] {m : ℕ} {B H : ℝ}

theorem directional_pos [Finite I] (hm : 0 < m) (e : I → X) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hb : 0 < B) (hh : 0 < H) (hl : ∀ x, |f x| ≤ B)
    (hu : ∀ t : List I, t.length = m → moment μ 2 (derivatives (t.map e) f) ≤ H^2)
    (t : List I) (hj : 0 < t.length) (hj' : t.length ≤ m) :
    (moment μ (power m t.length) (derivatives (t.map e) f)) ^ (power m t.length)⁻¹ ≤
      level m B H t.length := by
  have : Finite (Words I m) := finite_words I m
  let T := derivativeFamily m e hf hk
  have hlow : ∀ i, T.ord i = 0 → ∀ x, |T.f i x| ≤ B := by
    rintro ⟨l,h⟩ he
    change l.length = 0 at he
    obtain rfl : l = [] := List.length_eq_zero_iff.mp he
    exact hl
  exact T.interpolation μ hm hb hh hlow (fun i hi => hu i.val hi) ⟨t,hj'⟩ hj

theorem directional [Finite I] (hm : 0 < m) (e : I → X) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hb : 0 ≤ B) (hh : 0 ≤ H) (hl : ∀ x, |f x| ≤ B)
    (hu : ∀ t : List I, t.length = m → moment μ 2 (derivatives (t.map e) f) ≤ H^2)
    (t : List I) (hj : 0 < t.length) (hj' : t.length ≤ m) :
    (moment μ (power m t.length) (derivatives (t.map e) f)) ^ (power m t.length)⁻¹ ≤
      level m B H t.length := by
  have hM : 0 < (m:ℝ) := by positivity
  have hleft : 0 ≤ 1 - (t.length:ℝ)/m := sub_nonneg.mpr
    ((div_le_one hM).mpr (by exact_mod_cast hj'))
  have hc : Continuous (fun δ => level m (B+δ) (H+δ) t.length) := by
    unfold level
    exact (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      (fun _ => Or.inr hleft))).mul ((continuous_const.add continuous_id).rpow_const
        (fun _ => Or.inr (by positivity)))
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hd : 0 < δ := hδ
  exact directional_pos μ hm e hf hk (by positivity : 0 < B+δ) (by positivity : 0 < H+δ)
    (fun x => (hl x).trans (le_add_of_nonneg_right hd.le))
    (fun s hs => (hu s hs).trans (pow_le_pow_left₀ hh (le_add_of_nonneg_right hd.le) _)) t hj hj'

end HaefligerThurston.Factor.GN
