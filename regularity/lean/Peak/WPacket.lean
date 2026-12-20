import Peak.WSeq
import Peak.CGroup
import Peak.RMassGood

/-! # Turning one selected ensemble and a finite mask partition into a packet -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology

variable {d : Shape}

lemma w_slow_one (N : ℕ → ℕ) : Slow (d := d) N 1 := by
  refine ⟨fun _ _ _ => by simp, fun _ => 0,tendsto_const_nhds,?_⟩
  intro m k _ x y
  simp

lemma w_probe_one {n : ℕ} (G : Grid d n) (z : Cell d n → Tone d)
    (i : Fin d.p) (a : D d) : G.probe z i a 1 = G.tensor z i a := by
  funext y l
  simp only [Grid.probe,Grid.tensor,Pi.one_apply,mul_one]

namespace WSeq

variable {x : E d} {r δ β a L μ : ℝ} (S : WSeq x r δ β a L)
  {ι : Type} [Fintype ι] {A : ι → Maps d}

def packet (W : Masks A S.N S.G μ) : Packet d ι W.L where
  μ l m := (S.G m).mass (W.w l m)
  t := W.t
  rep := W.rep
  U i l j := batchP S.N S.G S.z (W.w l) i (A j)⁻¹
  D i l j m := (S.G m).second (S.z m) i (A j m)⁻¹ (W.w l m)
  V i := batchP S.N S.G S.z 1 i 1

lemma cost_one (ha : 0 < a) : 1 ≤ cost d a := by
  have h : 0 ≤ 20 * (d.p:ℝ) / a := by positivity
  unfold cost
  linarith

lemma packet_regular (W : Masks A S.N S.G μ) (hA : ∀ j, uniformD (A j))
    (i : Fin d.p) (l : W.L) (j : ι) : good ((S.packet W).U i l j) :=
  r_probe_good (hA j).inv S.data S.valid (W.slow l) i

lemma packet_witness (W : Masks A S.N S.G μ) (i : Fin d.p) :
    good ((S.packet W).V i) ∧ err (forms (S.f i) - (S.packet W).V i) := by
  refine ⟨r_probe_good uniformD_one S.data S.valid (w_slow_one S.N) i,?_⟩
  intro ε he
  filter_upwards [S.hη.eventually (gt_mem_nhds he)] with m hm
  intro y
  change ‖form (S.f i m) y - (S.G m).probe (S.z m) i 1 1 y‖ ≤ ε
  rw [w_probe_one]
  exact (S.approx m i y).trans hm.le

lemma packet_weak (hrule : ProbeRule d) (W : Masks A S.N S.G μ)
    (hL : 1 ≤ L) (hA : ∀ j, uniformD (A j)) (i : Fin d.p) (l : W.L) (j : ι)
    (w : Weight d) (k : Ind d) (hw : lip w) :
    Tendsto (fun m => ∫ y, w m y * (S.packet W).U i l j m y k) atTop (𝓝 0) :=
  (hrule hL S.hN S.data S.valid (W.slow l)).weak i (A j)⁻¹ w k (hA j).inv hw

lemma packet_rule (hrule : ProbeRule d) (W : Masks A S.N S.G μ) {e : ι} (he : A e = 1)
    (hL : 1 ≤ L) (hA : ∀ j, uniformD (A j)) (i : Fin d.p) (l : W.L) (j : ι)
    (g : Maps d) (hg : uniformD g) :
    Tendsto (fun m => observe (g*A j) ((S.packet W).U i l e) 1 m -
      observe (A j) ((S.packet W).U i l e) 1 m -
      observe g ((S.packet W).U i l j) 1 m) atTop (𝓝 0) := by
  simp only [packet,he,inv_one]
  exact (hrule hL S.hN S.data S.valid (W.slow l)).rule i g (A j) hg (hA j)

end WSeq
end Peak
