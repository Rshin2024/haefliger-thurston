import FiniteDirect.Order
import FiniteDirect.FoldGraph
import FiniteDirect.StripSqueeze

/-! Pullback by local spatial diffeomorphisms of the prescribed order.
The family fixes an ambient neighborhood of the constrained faces. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open FiniteOrderTools Strip Plaque Filter Set
open scoped Topology ContDiff unitInterval

variable {n k m : ℕ} {R : Region n} {T : Data n k} {U : Data n m}

private def diag (p : Spot n m) : Δ m × Δ m × E n := (p.1,p.1,p.2)

lemma assemble {q : Spot n m → Spot n k} (hK : IsCompact R.K)
    (h : ∀ p : Spot n m, p.2 ∈ R.K → ∃ U, ChartAt U p.1 p.2 ∧ Matches U T q p) :
    ∃ U : Data n m, ∀ p : Spot n m, p.2 ∈ R.K →
      ChartAt U p.1 p.2 ∧ Matches U T q p := by
  let K := diag '' ((univ : Set (Δ m)) ×ˢ R.K)
  have hc : IsCompact K := (isCompact_univ.prod hK).image
    (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd))
  let x (u : ↥K) : Spot n m := (u.val.1,u.val.2.2)
  have cx : Continuous x :=
    continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd
  have recover (u : ↥K) : diag (x u) = u.val := by
    obtain ⟨a,_,he⟩ := u.property
    unfold x
    rw [← he]
    rfl
  have inside (u : ↥K) : (x u).2 ∈ R.K := by
    obtain ⟨a,h₁,he⟩ := u.property
    unfold x
    rw [← he]
    exact h₁.2
  choose W hw he using fun u : ↥K => h (x u) (inside u)
  let f := fun (u : ↥K) (p : Δ m × Δ m × E n) => W u p.1 p.2.1 p.2.2
  have ha (u : ↥K) : ∀ᶠ v in 𝓝 u, f u =ᶠ[𝓝 v.val] f v := by
    have hj := (isOpen_chartAt (W u)).eventually_mem
      (show x u ∈ {p : Spot n m | ChartAt (W u) p.1 p.2} from hw u)
    filter_upwards [(cx.tendsto u).eventually ((he u).near.and hj)] with v hv
    rw [← recover v]
    exact hv.1.unique (he v) hv.2
  obtain ⟨F,hF⟩ := glue_on hc f ha
  let A : Data n m := fun s t z => F (s,t,z)
  refine ⟨A,fun p hp => ?_⟩
  let u : ↥K := ⟨diag p,p,⟨mem_univ _,hp⟩,rfl⟩
  have hA : Here A (W u) p.1 p.2 := hF u
  obtain ⟨φ,ψ,hφ⟩ := hw u
  exact ⟨⟨φ,ψ,hφ.congr (U := A) (hA.mono fun _ e => e.symm)⟩,(he u).congr_left hA⟩

omit [FiniteDirect.Regularity] in
lemma Matches.horizontal {p : Spot n m} {q : Spot n m → Spot n k} (h : Matches U T q p)
    (hc : Continuous q) (ht : Here T (Plaque.constant n k) (q p).1 (q p).2)
    {g : E n → E n} (he : ∀ᶠ z in 𝓝 p, (q z).2 = g z.2) :
    Here U (Plaque.constant n m) p.1 p.2 := by
  let s : Δ m × Δ m × E n := (p.1,p.1,p.2)
  let a : Δ m × Δ m × E n → Spot n m := fun z => (z.1,z.2.2)
  let b : Δ m × Δ m × E n → Spot n m := Prod.snd
  have ha : Tendsto a (𝓝 s) (𝓝 p) := (continuous_fst.prodMk continuous_snd.snd).tendsto s
  have hb : Tendsto b (𝓝 s) (𝓝 p) := continuous_snd.tendsto s
  have hu := (hc.tendsto p).comp ha
  have hv := (hc.tendsto p).comp hb
  filter_upwards [(ha.prodMk_nhds hb).eventually h,
    (hu.fst_nhds.prodMk_nhds (hv.fst_nhds.prodMk_nhds hu.snd_nhds)).eventually ht,
    ha.eventually he,hb.eventually he] with z hz hT h₁ h₂
  exact hz.mpr (hT.trans (h₁.trans h₂.symm))

structure Move (R : Region n) where
  f : ℝ → E n → E n
  smooth : ContDiff ℝ FiniteDirect.order (fun z : ℝ × E n => f z.1 z.2)
  start : ∀ x, f 0 x = x
  maps : ∀ t : I, ∀ x ∈ R.K, f t.val x ∈ R.K
  fixed : ∀ x ∈ R.B, ∀ᶠ y in 𝓝 x, ∀ t : I, f t.val y = y
  invert : ∀ t : I, ∀ x ∈ R.K, IsUnit (fderiv ℝ (f t.val) x)

namespace Move
variable (P : Move R)

def mark (c : V m → Bool) : Mark m m := fun i => (i,c i)

def travel (c : V m → Bool) (p : Spot n m) : Spot n m :=
  (p.1,P.f (clock (mark c) p.1).val p.2)

def raw (c : V m → Bool) (z : Whole n m) : Whole n m :=
  (z.1,P.f (FunOnFinite.linearMap ℝ ℝ (bit (mark c)) z.1 0) z.2)

lemma raw_smooth (c : V m → Bool) : ContDiff ℝ FiniteDirect.order (P.raw c) := by
  apply contDiff_fst.prodMk
  apply P.smooth.comp (f := fun z : Whole n m =>
    (FunOnFinite.linearMap ℝ ℝ (bit (mark c)) z.1 0,z.2))
  refine ContDiff.prodMk ?_ contDiff_snd
  exact (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
    ((FunOnFinite.linearMap ℝ ℝ (bit (mark c))).toContinuousLinearMap.contDiff.comp contDiff_fst)

lemma travel_cont (c : V m → Bool) : Continuous (P.travel c) :=
  continuous_fst.prodMk ((P.raw_smooth c).continuous.comp lift_cont).snd

lemma local_pull (c : V m → Bool) {p : Spot n m} (hp : p.2 ∈ R.K) {u : Germ R m} :
    ∃ W, ChartAt W p.1 p.2 ∧ Matches W (rep u) (P.travel c) p := by
  let q := P.travel c p
  let t := clock (mark c) p.1
  obtain ⟨φ,ψ,h⟩ := (valid u).chart q.1 q.2 (P.maps t _ hp)
  have hg := Regular.of_chart (p := q) h
  have hr : Regular (φ ∘ P.raw c) p := by
    constructor
    · exact (((P.raw_smooth c).continuous.tendsto (lift p)).eventually hg.smooth).mono
        fun z hz => hz.comp z (P.raw_smooth c).contDiffAt
    change IsUnit (fderiv ℝ ((slice φ p.1) ∘ P.f t.val) p.2)
    have hφ : DifferentiableAt ℝ (slice φ p.1) (P.f t.val p.2) :=
      (hg.smooth.self_of_nhds.comp (P.f t.val p.2) (f := fun y => (p.1.val,y))
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hd : ContDiff ℝ FiniteDirect.order (P.f t.val) :=
      P.smooth.comp (f := fun x => (t.val,x)) (contDiff_const.prodMk contDiff_id)
    rw [fderiv_comp p.2 hφ ((hd.differentiable (by simp)) _)]
    exact hg.invert.mul (P.invert t _ hp)
  obtain ⟨W,hw,hW⟩ := hr.chart
  exact ⟨W,hw,Matches.of_reads hW (Reads.of_chart h) (P.travel_cont c) fun _ => rfl⟩

lemma exists_pull (hK : IsCompact R.K) (hB : R.B ⊆ R.K)
    (u : Germ R k) (c : V k → Bool) :
    ∃ v : Germ R k, Tracks v u (P.travel c) := by
  obtain ⟨W,hW⟩ := assemble (q := P.travel c) (T := rep u) hK
    (fun _ hp => P.local_pull c hp)
  have hv : Valid R W := by
    refine ⟨fun a x hx => (hW (a,x) hx).1,fun a x hx => ?_⟩
    have he := P.fixed x hx
    have hh : (P.travel c (a,x)).2 = x := he.self_of_nhds _
    refine (hW (a,x) (hB hx)).2.horizontal (g := id) (P.travel_cont c)
      ((valid u).fixed _ _ (show (P.travel c (a,x)).2 ∈ R.B by rw [hh]; exact hx)) ?_
    exact ((continuous_snd.tendsto (a,x)).eventually he).mono fun z hz => hz _
  exact ⟨ofData R W hv,fun p hp =>
    (hW p hp).2.congr_left (rep_ofData R W hv p.1 p.2 hp)⟩

end Move
end FiniteTransport.Box.Fold
