import FiniteDirect.Order
import FiniteDirect.BoxChangeChart

/-! A compact region presented by one Euclidean coordinate on its interior. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

open FiniteOrderTools.FiniteGerms (Chart)

structure Window (R : Region n) where
  f : Chart (E n)
  compact : IsCompact R.K
  entire : ∀ y, y ∈ f.map.source
  interior : ∀ x, x ∈ f.map.target ↔ x ∈ R.K ∧ x ∉ R.B

open Change
namespace Window
variable (win : Window R)

theorem live (y : E n) : win.f.map y ∈ R.K :=
  ((win.interior _).mp (win.f.map.map_source (win.entire y))).1

omit [FiniteDirect.Regularity] in
lemma miss (T : Data n k) :
    IsOpen {p : Δ k × E n | Here T (Plaque.constant n k) p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hc : Continuous (fun z : Δ k × E n => (z.1,z.1,z.2)) :=
    continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
  exact (hc.tendsto p).eventually (eventually_eventually_nhds.mpr hp)

omit [FiniteDirect.Regularity] in
private lemma compact_out {A V : Type} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup V] (K : Set V) (hc : IsCompact K)
    (e : OpenPartialHomeomorph V V) (full : ∀ y, y ∈ e.source)
    (lands : ∀ y, e y ∈ K) (P : A → V → Prop)
    (op : IsOpen {p : A × V | P p.1 p.2})
    (live : ∀ a x, x ∈ K → ¬ P a x → x ∈ e.target) :
    ∃ C : ℝ, ∀ a y, C < ‖y‖ → P a (e y) := by
  let S := (Set.univ ×ˢ K) ∩ {p : A × V | P p.1 p.2}ᶜ
  have hs : IsCompact S := (isCompact_univ.prod hc).inter_right op.isClosed_compl
  let D : Set V := Prod.snd '' S
  have hd : IsCompact D := hs.image continuous_snd
  have he : D ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact live _ _ hp.1.2 hp.2
  have hbd : IsCompact (e.symm '' D) := hd.image_of_continuousOn (e.continuousOn_symm.mono he)
  obtain ⟨C,hC⟩ := hbd.exists_bound_of_continuousOn (f := fun y => y) continuousOn_id
  refine ⟨C,fun a y hy => ?_⟩
  by_contra h
  have hm : e y ∈ D := ⟨(a,e y),⟨⟨Set.mem_univ _,lands y⟩,h⟩,rfl⟩
  exact hy.not_ge (hC y ⟨e y,hm,e.left_inv (full y)⟩)

lemma excluding {A : Type} [TopologicalSpace A] [CompactSpace A] (P : A → E n → Prop)
    (op : IsOpen {p : A × E n | P p.1 p.2}) (ok : ∀ a x, x ∈ R.B → P a x) :
    ∃ C : ℝ, ∀ a y, C < ‖y‖ → P a (win.f.map y) :=
  compact_out R.K win.compact win.f.map win.entire win.live P op
    (fun a x hx hp => (win.interior x).mpr ⟨hx,fun h => hp (ok a x h)⟩)

lemma bounds (t : Valid R T) :
    ∃ C : ℝ, ∀ a y, C < ‖y‖ → Here (wrap win.f T) (Plaque.constant n k) a y := by
  obtain ⟨C,hC⟩ := win.excluding (Here T (Plaque.constant n k)) (miss T) t.fixed
  exact ⟨C,fun a y hy => horizontal win.f (win.entire y) (hC a y hy)⟩

lemma back_fixed {t : Data n k} (ht : Supported t) {x : E n} (hx : x ∈ R.B)
    (a : Δ k) : Here (wrap win.f.inverse t) (Plaque.constant n k) a x := by
  obtain ⟨r,h⟩ := ht
  let C := win.f.map '' Metric.closedBall 0 r
  have hc : IsClosed C := ((isCompact_closedBall _ _).image_of_continuousOn
    (win.f.map.continuousOn.mono (fun y _ => win.entire y))).isClosed
  have he : x ∉ C := by
    rintro ⟨y,_,rfl⟩
    exact ((win.interior _).mp (win.f.map.map_source (win.entire y))).2 hx
  apply horizontal_outside win.f.inverse hc _ a he
  intro y hy hn u v
  apply h
  by_contra! hw
  exact hn ⟨win.f.map.symm y,mem_closedBall_zero_iff.mpr hw,win.f.map.right_inv hy⟩

lemma back_valid {t : Data n k} (ht : Supported t) (hm : ∀ a x, ChartAt t a x) :
    Valid R (wrap win.f.inverse t) := by
  refine ⟨fun a x hx => ?_,fun a x hx => win.back_fixed ht hx a⟩
  by_cases hb : x ∈ R.B
  · obtain ⟨φ,ψ,p⟩ := (constant_valid R k).chart a x hx
    have he := win.back_fixed ht hb a
    exact ⟨φ,ψ,p.congr (he.mono fun _ e => e.symm)⟩
  · exact chart win.f.inverse ((win.interior x).mpr ⟨hx,hb⟩) (hm a _)

def field {T : Data n k} (h : Valid R T) : Field n k where
  maps _ _ := wrap win.f T
  chart a y := Change.chart win.f (win.entire y) (h.chart a _ (win.live y))
  agreement _ _ := Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
  exterior := win.bounds h

end Window

end FiniteTransport.Box
