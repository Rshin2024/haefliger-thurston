import Peak.WTransfer
import Peak.WHit
import Peak.WPick
import Peak.CSeparate
import Peak.QInterface

/-! # Limit identities for empirical Gram pairings -/
noncomputable section
namespace Peak.WSeq
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L μ : ℝ}
    (S : WSeq x r δ β a L) {ι : Type} [Fintype ι] {A : ι → Maps d}

lemma packet_pair (W : Masks A S.N S.G μ) (hA : ∀ a, uniformD (A a))
    (i : Fin d.p) (l k : W.L) (s t : ι) :
    Tendsto (fun m => test ((S.packet W).U i l s) ((S.packet W).U i k t) 1 m -
      ∫ y, (S.G m).meanGram (S.u m) i i (A s m)⁻¹ (A t m)⁻¹ (W.w l m) (W.w k m) y)
      atTop (𝓝 0) := by
  simp only [packet,Peak.W.test_batch]
  exact S.gram_close (A s)⁻¹ (A t)⁻¹ (hA s).inv (hA t).inv (W.w l) (W.w k)
    (W.form l) (W.form k) (W.slow l) (W.slow k) i i

lemma packet_cross (W : Masks A S.N S.G μ) (hA : ∀ a, uniformD (A a))
    (i : Fin d.p) (l k : W.L) (s t : ι)
    (hs : W.rep l s = s) (ht : W.rep k t = t) (hne : s ≠ t) :
    Tendsto (test ((S.packet W).U i l s) ((S.packet W).U i k t) 1) atTop (𝓝 0) :=
  Peak.W.tendsto_gram (S.packet_pair W hA i l k s t)
    (W.mean_cross S.hN hA S.data S.hC S.hη S.pos S.law i l k s t hs ht hne)

lemma packet_tie (htie : Q.Tied d) (ha : 0 < a) (hL : 1 ≤ L)
    (W : Masks A S.N S.G μ) (hA : ∀ a, uniformD (A a))
    (i : Fin d.p) (l : W.L) (s t : ι) (he : W.rep l s = W.rep l t) :
    Tendsto (test ((S.packet W).U i l s - (S.packet W).U i l t)
      ((S.packet W).U i l s - (S.packet W).U i l t) 1) atTop (𝓝 0) := by
  have h := Peak.W.tendsto_tie (S.packet_pair W hA i l l s s)
    (S.packet_pair W hA i l l s t) (S.packet_pair W hA i l l t t)
    (htie S.data ha hL S.hN S.law hA W i l s t he)
  exact h.congr fun m => (Peak.W.test_sub (S.packet_regular W hA i l s)
    (S.packet_regular W hA i l t) m).symm

lemma packet_witness_pair (W : Masks A S.N S.G μ) (hA : ∀ a, uniformD (A a))
    (j i : Fin d.p) (l : W.L) (s : ι) :
    Tendsto (fun m => test ((S.packet W).V j) ((S.packet W).U i l s) 1 m -
      ∫ y, (S.G m).meanGram (S.u m) j i 1 (A s m)⁻¹ 1 (W.w l m) y)
      atTop (𝓝 0) := by
  simp only [packet,Peak.W.test_batch]
  exact S.gram_close 1 (A s)⁻¹ uniformD_one (hA s).inv 1 (W.w l)
    (fun m => Form.one _ W.J W.one) (W.form l) (w_slow_one _) (W.slow l) j i

lemma packet_miss (W : Masks A S.N S.G μ) (hA : ∀ a, uniformD (A a))
    {e : ι} (he : A e = 1) (j i : Fin d.p) (l : W.L) (s : ι)
    (hs : W.rep l s ≠ W.rep l e) :
    Tendsto (test ((S.packet W).V j) ((S.packet W).U i l s) 1) atTop (𝓝 0) :=
  Peak.W.tendsto_gram (S.packet_witness_pair W hA j i l s)
    (W.mean_miss S.hN hA S.data S.hC S.hη S.pos S.law e he j i l s hs)

lemma packet_hit (W : Masks A S.N S.G μ) (hA : ∀ a, uniformD (A a))
    {e : ι} (he : A e = 1) (j i : Fin d.p) (l : W.L) :
    Tendsto (fun m => test ((S.packet W).V j) ((S.packet W).U i l e) 1 m -
      (if i = j then (S.packet W).μ l m else 0)) atTop (𝓝 0) := by
  refine (S.packet_witness_pair W hA j i l e).congr fun m => ?_
  rw [he, Pi.one_apply, inv_one,
    (S.data m).meanGram_id (S.law m) j i (r_slow_cont (W.slow l) m)]
  rfl

end Peak.WSeq
