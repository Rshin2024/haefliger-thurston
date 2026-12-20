import FactorRealIncrement

/-!
# Error of the entire low-frequency commutator word

The displacement is exactly the sum of the infinitesimal brackets and
the explicit increments, each at the correct inverse argument.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff commutatorElement

variable {I : Type} [Fintype I] [DecidableEq I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {δ : ℝ} {h : Jet I} {f : Space I → Space I}

namespace Frame
variable (F : Frame I m)

def errors (δ : ℝ) (f : Space I → Space I) : List (Fin m) → Space I → Space I
  | [] => 0
  | i::l => F.increment δ f i l + errors δ f l

omit [DecidableEq I] in
lemma errors_smooth (δ : ℝ) (hf : ContDiff ℝ ∞ f) (l : List (Fin m)) :
    ContDiff ℝ ∞ (F.errors δ f l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact (F.increment_smooth δ hf i l).add ih

omit [DecidableEq I] in
lemma errors_compact (hd : Range δ) (hs : InnerSupport f) (l : List (Fin m)) :
    HasCompactSupport (F.errors δ f l) := by
  induction l with
  | nil => exact HasCompactSupport.zero
  | cons i l ih => exact (F.increment_compact hd hs i l).add ih

omit [DecidableEq I] in
lemma errors_exact
    (hh : ∀ i, Pair (F.motion i) (time δ) (F.second i f) (F.left δ i) (F.right δ f i))
    (l : List (Fin m)) :
    displacement (word (l.map (F.cell δ f))) = F.errors δ f l +
      (l.map (fun i => (F.motion i).bracket (F.second i f))).sum := by
  induction l with
  | nil => simp only [List.map_nil,word,displacement_one,errors,List.sum_nil,add_zero]
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,errors]
    change displacement (⁅F.left δ i,F.right δ f i⁆ * word (l.map (F.cell δ f))) = _
    rw [(hh i).contribution,ih]
    unfold increment
    dsimp only
    abel

omit [DecidableEq I] in
lemma difference_exact (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (hh : ∀ i, Pair (F.motion i) (time δ) (F.second i f) (F.left δ i) (F.right δ f i)) :
    displacement (word (F.list δ f)) - f = F.errors δ f (List.ofFn id) := by
  have he := F.errors_exact hh (List.ofFn (id : Fin m → Fin m))
  simp only [List.map_ofFn,Function.comp_id,List.sum_ofFn] at he
  have hsum : (∑ i, (F.motion i).bracket (F.second i f)) = f := by
    funext x
    rw [Finset.sum_apply]
    exact F.split f hf hs x
  rw [hsum] at he
  exact sub_eq_iff_eq_add.mpr he

variable (μ)

lemma errors_order (hd : Range δ) (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (r : ℕ) {K : ℝ}
    (hh : ∀ i (l : List (Fin m)), l.length ≤ m → orderNorm μ r (F.increment δ f i l) ≤ K)
    (l : List (Fin m)) (hl : l.length ≤ m) :
    orderNorm μ r (F.errors δ f l) ≤ l.length*K := by
  induction l with
  | nil => simp only [errors,List.length_nil,Nat.cast_zero,zero_mul,order_zero,le_refl]
  | cons i l ih =>
    have hlen : l.length ≤ m := Nat.le_trans (Nat.le_succ _) hl
    rw [errors,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*K)]
    exact (order_add μ (F.errors_smooth δ hf l) (F.increment_smooth δ hf i l)
      (F.errors_compact hd hs l) (F.increment_compact hd hs i l) r).trans
      (add_le_add (hh i l hlen) (ih hlen))

end Frame

namespace Plan
variable {F : Frame I m} [Nonempty I] (z : Plan μ F s)

theorem word_error (i r : ℕ) (hr : core I ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, z.Small δ → ∀ (p : Smoothing μ (freq δ) z.C)
      (h : Jet I), h ∈ onBall μ s (δ^16) → ∀ Q, OrderBounds z p h i r Q →
        orderNorm μ r (displacement (word (F.list δ (p.p h))) - p.p h) ≤ C*δ^2*Q := by
  obtain ⟨C,hC,hc⟩ := z.increment_order i r hr
  refine ⟨m*C,by positivity,?_⟩
  intro δ H p v hv Q o
  have hs := p.inner_support H.toRange v
  rw [F.difference_exact (p.smooth v) hs (H.pair p hv)]
  have hl : (List.ofFn (id : Fin m → Fin m)).length ≤ m := by simp
  apply (F.errors_order μ H.toRange (p.smooth v) hs r (hc H p v hv Q o) _ hl).trans
  rw [List.length_ofFn]
  exact le_of_eq (by ring)

end Plan
end HaefligerThurston.Factor.Concrete
