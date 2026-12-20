import FiniteDirect.Order
import FiniteDirect.FramePatchInitial

/-!
# Agreement of two local inverses on the admitted coordinates

Only coefficients of live charts may be used. Choose one such chart i.
In the second system the candidate root is obtained by applying the
inverse i-chart to the first system's reading in that chart.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front
namespace Patch
variable {d : FramedCover n m X} {b : Buffer d} {x : X}
variable {p q : Patch n m} {i j k : IX m} {C : Param n m}

lemma Fits.same_germ (h : p.Fits b x) (l : q.Fits b x)
    (hi : x ∈ b.L i) (hj : x ∈ b.L j) :
    (p.switch i j).map =ᶠ[𝓝 (p.read i (central d x))] (q.switch i j).map := by
  have hp := (h.valid.arrow i j).symm
  have hq := l.valid.arrow i j
  have eq := hp.trans <| (h.edge_eq (h.includes i hi) (h.includes j hj)).trans <|
    (l.edge_eq (l.includes i hi) (l.includes j hj)).symm.trans hq
  exact (germ_eq.mp eq).2

lemma Fits.same_near (h : p.Fits b x) (l : q.Fits b x)
    (hi : x ∈ b.L i) (hj : x ∈ b.L j) :
    ∀ᶠ C in 𝓝 (central d x), (p.switch i j).map =ᶠ[𝓝 (p.read i C)] (q.switch i j).map :=
  (h.valid.smooth i).continuousAt.eventually (eventually_eventually_nhds.mpr
    (h.same_germ l hi hj))

def merge (p q : Patch n m) (i : IX m) (C : Param n m) :=
  (q.g i).map.symm (p.read i C)

lemma Fits.merge_zero (h : p.Fits b x) (l : q.Fits b x) (hi : x ∈ b.L i) :
    p.merge q i (central d x) = d.v q.anchor x := by
  unfold merge
  rw [h.read (h.includes _ hi),←l.read_label (l.includes _ hi)]
  exact (q.g i).map.left_inv (l.dom i)

lemma Fits.merge_dom (h : p.Fits b x) (l : q.Fits b x) (hi : x ∈ b.L i) :
    ∀ᶠ C in 𝓝 (central d x), (C.1,p.merge q i C) ∈ q.F.map.source := by
  have hc : p.read i (central d x) ∈ (q.g i).map.target := by
    rw [h.read (h.includes _ hi),←l.read_label (l.includes _ hi)]
    exact (q.g i).map.map_source (l.dom i)
  have hu : ContinuousAt (p.merge q i) (central d x) :=
    ((q.g i).map.symm.continuousAt hc).comp (h.valid.smooth i).continuousAt
  have hv : ((central d x).1,p.merge q i (central d x)) ∈ q.F.map.source := by
    rw [h.merge_zero l hi]
    exact l.source
  exact (continuousAt_fst.prodMk hu).eventually (q.F.map.open_source.eventually_mem hv)

lemma Fits.merge_read (h : p.Fits b x) (l : q.Fits b x) (hi : x ∈ b.L i) :
    ∀ᶠ C in 𝓝 (central d x), ∀ j, x ∈ b.L j →
      (q.g j).map (p.merge q i C) = p.read j C := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
  filter_upwards [h.valid.near,h.same_near l hi hj] with C hc hg
  exact hg.eq_of_nhds.symm.trans (hc.change_read i j)

lemma Fits.merge_solves (h : p.Fits b x) (l : q.Fits b x) (hi : x ∈ b.L i) :
    ∀ᶠ C in 𝓝 (central d x), b.Permitted x C →
      q.root C = p.merge q i C := by
  filter_upwards [h.valid.near,h.merge_dom l hi,h.merge_read l hi] with C v hc hs
  intro hc'
  have eq : q.F.map (C.1,p.merge q i C) = C := by
    rw [q.law]
    refine Prod.ext rfl ?_
    change ∑ j, C.1 j ((q.g j).map (p.merge q i C)) = C.2
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) v.mean
    by_cases hj : x ∈ b.L j
    · rw [hs _ hj]
    · rw [hc' _ hj]
      rfl
  have he : q.F.map.symm C = (C.1,p.merge q i C) :=
    (congrArg q.F.map.symm eq.symm).trans (q.F.map.left_inv hc)
  exact congrArg Prod.snd he

def Agree (p q : Patch n m) (b : Buffer d) (x : X) (C : Param n m) : Prop :=
  ∀ᶠ z in 𝓝 C, b.Permitted x z → ∀ i, x ∈ b.L i →
    p.read i z = q.read i z ∧ ∀ j, x ∈ b.L j → p.edge i j z = q.edge i j z

lemma Fits.agree (h : p.Fits b x) (l : q.Fits b x) :
    p.Agree q b x (central d x) := by
  obtain ⟨a,ha⟩ := b.exists_label x
  have hg : ∀ᶠ C in 𝓝 (central d x), ∀ i, x ∈ b.L i → ∀ j, x ∈ b.L j →
      (p.switch i j).map =ᶠ[𝓝 (p.read i C)] (q.switch i j).map :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_all.mpr fun j => eventually_all.mpr fun hj => h.same_near l hi hj
  unfold Agree
  filter_upwards [h.valid.near,l.valid.near,h.merge_read l ha,h.merge_solves l ha,hg]
    with C hp hq h₁ h₂ hsame
  intro hc i hi
  have e : p.read i C = q.read i C := (h₁ i hi).symm.trans
    (congrArg (q.g i).map (h₂ hc).symm)
  refine ⟨e,fun j hj => ?_⟩
  rw [hp.arrow i j,hq.arrow i j]
  exact germ_eq.mpr ⟨e,hsame i hi j hj⟩

lemma Agree.near (h : p.Agree q b x C) : ∀ᶠ z in 𝓝 C, p.Agree q b x z :=
  eventually_eventually_nhds.mpr h

lemma Agree.tighter {y : X} (h : p.Agree q b x C) (hh : ∀ i, y ∈ b.L i → x ∈ b.L i) :
    p.Agree q b y C := by
  unfold Agree at *
  filter_upwards [h] with z hz
  intro he i hi
  have r := hz (b.tighter hh he) i (hh i hi)
  exact ⟨r.1,fun j hj => r.2 j (hh j hj)⟩

end Patch

end Front
end FiniteOrderTools.FiniteGerms
