import FiniteDirect.Order
import FiniteDirect.BoxObject
import FiniteDirect.PlaqueChartsRecenter

/-! A pulled-back chart is determined by the germ of the equivalence
relation of lying on the same plaque. This formulation works even when
the parameter map depends on the spatial variable. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter
open scoped Topology ContDiff

abbrev Spot (n k : ℕ) := Δ k × E n
abbrev Whole (n k : ℕ) := Parameters k × E n

variable {n k m j : ℕ} {R : Region n}

def lift (p : Spot n k) : Whole n k := (p.1.val,p.2)

omit [FiniteDirect.Regularity] in
lemma lift_cont : Continuous (lift (n:=n) (k:=k)) :=
  continuous_fst.subtype_val.prodMk continuous_snd

def same (T : Data n k) (p q : Spot n k) : Prop := T p.1 q.1 p.2 = q.2

def Reads (T : Data n k) (φ : ChartMap n k) (p : Spot n k) : Prop :=
  ∀ᶠ q : Spot n k × Spot n k in 𝓝 (p,p),
    same T q.1 q.2 ↔ φ (lift q.1) = φ (lift q.2)

def Matches (U : Data n m) (T : Data n k) (F : Spot n m → Spot n k) (p : Spot n m) : Prop :=
  ∀ᶠ q : Spot n m × Spot n m in 𝓝 (p,p),
    same U q.1 q.2 ↔ same T (F q.1) (F q.2)

def Tracks (u : Germ R m) (v : Germ R k) (F : Spot n m → Spot n k) : Prop :=
  ∀ p : Spot n m, p.2 ∈ R.K → Matches (rep u) (rep v) F p

variable {p : Spot n m} {T U : Data n m} {A B : Data n k} {φ ψ : ChartMap n m}
    {F : Spot n m → Spot n k} {G : Spot n k → Spot n j}

omit [FiniteDirect.Regularity] in
lemma Reads.near {T : Data n m} (h : Reads T φ p) :
    ∀ᶠ z in 𝓝 p, Reads T φ z :=
  (continuous_id.prodMk continuous_id).continuousAt.eventually (eventually_eventually_nhds.mpr h)

omit [FiniteDirect.Regularity] in
lemma Matches.near (h : Matches T A F p) :
    ∀ᶠ z in 𝓝 p, Matches T A F z :=
  (continuous_id.prodMk continuous_id).continuousAt.eventually (eventually_eventually_nhds.mpr h)

lemma Reads.of_chart (h : ChartData T p.1 p.2 φ ψ) : Reads T φ p := by
  let map₀ := fun q : Spot n m × Spot n m => (q.1.1, q.2.1, q.1.2)
  have hm : Continuous map₀ := continuous_fst.fst.prodMk
    (continuous_snd.fst.prodMk continuous_fst.snd)
  have hφ := h.tendsto_phi (continuous_fst.fst.tendsto (p,p))
    (continuous_fst.snd.tendsto (p,p))
  have hr := h.inverse_along (continuous_snd.fst.tendsto (p,p)) hφ
  filter_upwards [(hm.tendsto (p,p)).eventually h.transport,
    (continuous_snd.tendsto (p,p)).eventually h.inverse,hr] with q he hy hx
  change T q.1.1 q.2.1 q.1.2 = q.2.2 ↔ φ (q.1.1.val,q.1.2) = φ (q.2.1.val,q.2.2)
  change T q.1.1 q.2.1 q.1.2 = ψ (q.2.1.val,φ (q.1.1.val,q.1.2)) at he
  rw [he]
  constructor
  · intro hq
    rw [← hq]
    exact hx.1.symm
  intro hq
  rw [hq]
  exact hy.2

omit [FiniteDirect.Regularity] in
lemma Matches.of_here (h : Here T U p.1 p.2) : Matches T U id p := by
  have hm : Continuous (fun q : Spot n m × Spot n m => (q.1.1,q.2.1,q.1.2)) :=
    continuous_fst.fst.prodMk (continuous_snd.fst.prodMk continuous_fst.snd)
  filter_upwards [(hm.tendsto (p,p)).eventually h] with q he
  exact iff_of_eq (congrArg (fun z => z = q.2.2) he)

lemma Matches.to_here (h : Matches T U id p) (ht : ChartAt T p.1 p.2) :
    Here T U p.1 p.2 := by
  obtain ⟨f,g,hf⟩ := ht
  let t : Δ m × Δ m × E n := (p.1,p.1,p.2)
  have he : Tendsto (fun z : Δ m × Δ m × E n => T z.1 z.2.1 z.2.2) (𝓝 t) (𝓝 p.2) := by
    have ht := hf.tendsto_phi (continuous_fst.tendsto t) (continuous_snd.snd.tendsto t)
    exact (hf.tendsto_psi (continuous_snd.fst.tendsto t) ht).congr'
      (hf.transport.mono fun _ e => e.symm)
  have hm : Tendsto (fun z : Δ m × Δ m × E n => ((z.1,z.2.2),(z.2.1,T z.1 z.2.1 z.2.2)))
      (𝓝 t) (𝓝 (p,p)) :=
    ((continuous_fst.tendsto t).prodMk_nhds (continuous_snd.snd.tendsto t)).prodMk_nhds
      ((continuous_snd.fst.tendsto t).prodMk_nhds he)
  exact (hm.eventually h).mono fun _ e => (e.mp rfl).symm

omit [FiniteDirect.Regularity] in
lemma Matches.comp {D : Data n j} (h : Matches T A F p)
    (g : Matches A D G (F p)) (hf : Continuous F) : Matches T D (G ∘ F) p := by
  have hc : Continuous (fun q : Spot n m × Spot n m => (F q.1,F q.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  exact (h.and ((hc.tendsto (p,p)).eventually g)).mono fun _ e => e.1.trans e.2

omit [FiniteDirect.Regularity] in
lemma Matches.congr_left (h : Matches T A F p) (e : Here U T p.1 p.2) :
    Matches U A F p :=
  (Matches.of_here (p := p) e).comp h continuous_id

lemma Matches.unique (h : Matches T A F p) (g : Matches U A F p)
    (ht : ChartAt T p.1 p.2) : Here T U p.1 p.2 := by
  apply Matches.to_here (p := p) _ ht
  exact (h.and g).mono fun _ e => e.1.trans e.2.symm

omit [FiniteDirect.Regularity] in
lemma Matches.of_reads {ψ : ChartMap n k} (ht : Reads T φ p) (ha : Reads A ψ (F p))
    (hf : Continuous F) (he : ∀ z, φ (lift z) = ψ (lift (F z))) : Matches T A F p := by
  have hc : Continuous (fun q : Spot n m × Spot n m => (F q.1,F q.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  filter_upwards [ht,(hc.tendsto (p,p)).eventually ha] with q hq hr
  exact hq.trans ((by rw [he,he] : φ (lift q.1) = φ (lift q.2) ↔
    ψ (lift (F q.1)) = ψ (lift (F q.2))).trans hr.symm)

lemma Tracks.unique {u v : Germ R m} {w : Germ R k} (h : Tracks u w F) (g : Tracks v w F) :
    u = v := by
  apply (eq_iff u v).mpr
  exact fun a x hx => (h (a,x) hx).unique (g (a,x) hx) ((valid u).chart _ _ hx)

lemma Tracks.comp {u : Germ R m} {v : Germ R k} {w : Germ R j} (h : Tracks u v F)
    (g : Tracks v w G) (hf : Continuous F) (hk : ∀ z, z.2 ∈ R.K → (F z).2 ∈ R.K) :
    Tracks u w (G ∘ F) :=
  fun p hp => (h p hp).comp (g _ (hk _ hp)) hf

lemma Tracks.refl (u : Germ R m) : Tracks u u id :=
  fun _ _ => Eventually.of_forall fun _ => Iff.rfl

end FiniteTransport.Box.Fold
