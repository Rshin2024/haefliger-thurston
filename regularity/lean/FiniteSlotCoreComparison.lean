import FiniteSlotCoreSupport

/-!
# No extra compact relations are introduced by a finite exceptional slot
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Set Assembly Filter
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement FreeAbelianGroup
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [IsEmpty J] [Finite W] [Finite I] {p n : ℕ} {U : Rooms I E}
  {D : System A E J} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {z : Col W (slots E M)}

lemma full_onto (h : D.Allows U.total)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (low : Basis.AcyclicBelow (ordinary E).complex p)
    (hn : n ≤ p) (hz : z ∈ (D.full H U.total).C.cycles n) :
    ∃ x ∈ (core W M U.total).C.cycles n, x - z ∈ (D.full H U.total).C.bounds n := by
  cases n with
  | zero =>
    rw [columns_zero _ _ z ((D.full H U.total).small _ hz.1)]
    exact ⟨0,AddSubgroup.zero_mem _,by rw [sub_zero];exact AddSubgroup.zero_mem _⟩
  | succ n =>
    obtain ⟨L,T,v,y,hv,hy,he⟩ := reduce_cycle h hz (show n+1 < n+3 by omega)
    let X := D.pile H T (periodic D.seam) (n+2)
    have hs : ∑ i, y i ∈ X.fit (n+1) := AddSubgroup.sum_mem _ (fun i _ =>
      D.into_pile H T _ (Nat.le_of_lt_succ i.isLt) _ (hy i))
    have hd : (columns W (slots E M)).d (∑ i, y i) = 0 := by
      have a := (D.full H U.total).C.sq (n+1) v hv
      change (columns W (slots E M)).d ((slots E M).d.comp v) = 0 at a
      rw [he,map_sub,show (columns W (slots E M)).d z = 0 from hz.2,zero_sub,neg_eq_zero] at a
      exact a
    obtain ⟨x,hx,w,hw,ew⟩ := (compact_pile H T h tail low (n+2)).onto hn ⟨hs,hd⟩
    have incl : Included (core W M (T.layer 0)) (core W M U.total) :=
      core_included (subset_closure.trans (T.contained 0))
    refine ⟨x,⟨incl _ hx.1,hx.2⟩,w-v,AddSubgroup.sub_mem _ (D.pile_inside H T (n+2) _ hw) hv,?_⟩
    change X.C.d (w-v) = x-z
    change X.C.d v = _ at he
    rw [map_sub,ew,he,sub_sub_sub_cancel_right]

lemma full_injective (h : D.Allows U.total)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (low : Basis.AcyclicBelow (ordinary E).complex p)
    (hn : n ≤ p) (hz : z ∈ (core W M U.total).C.cycles n)
    (hb : z ∈ (D.full H U.total).C.bounds n) :
    z ∈ (core W M U.total).C.bounds n := by
  cases n with
  | zero =>
    rw [columns_zero _ _ z ((core W M U.total).small _ hz.1)]
    exact AddSubgroup.zero_mem _
  | succ n =>
    obtain ⟨v,hv,he⟩ := hb
    change (slots E M).d.comp v = z at he
    obtain ⟨K,hk,ek,hp⟩ := uniform_core hz.1
    obtain ⟨L,T,kL,_,g⟩ := reduction h hv hk ek (show n+2 < n+4 by omega)
    have hd := ((D.mem H).mp (D.core_full H h _ hz.1)).2.2.1
    obtain ⟨S,hS,hs⟩ := finite_columns (M:=slots E M) (z:=z)
      (fun w => (drop A E).ker_block (hd w))
    have f := fragment_span A (T.selectors (n+4)) (T.good _)
      (show n+1 < Fintype.card (Fin (n+4)) by rw [Fintype.card_fin];omega) hS
    obtain ⟨k,⟨hg,hy,ei⟩,hf⟩ := (g.and f).exists
    let X := D.pile H T (periodic D.seam) (n+3)
    let R := core W M (T.layer 0)
    let Z := columns W (slots E M)
    have cmp : Computes R X p := compact_pile H T h tail low _
    have ek' : K ⊆ T.layer 0 := kL.trans T.begin
    have h₀ : z ∈ R.C.cycles (n+1) := by
      refine ⟨core_iff.mpr ⟨(core_iff.mp hz.1).1,?_⟩,hz.2⟩
      exact fun w => span_mono (fun _ hx => ⟨⟨K,hk,ek',hx.1⟩,hx.2⟩) (hp w)
    let q := (Trees.hom A (T.selectors (n+4)) k).comp v
    let r := (Trees.hom A (T.selectors (n+4)) k).comp z
    let y := ∑ i, (Trees.part A (T.selectors (n+4)) i k).comp v
    have hy' : y ∈ X.fit (n+2) := AddSubgroup.sum_mem _ (fun i _ =>
      D.into_pile H T _ (Nat.le_of_lt_succ i.isLt) _ (hy i))
    have hr : r ∈ R.fit (n+2) := hf.core_hom hk ek' hs hp hd
    have inc : Included R (core W M U.total) :=
      core_included (subset_closure.trans (T.contained 0))
    have b : z ∈ X.C.bounds (n+1) := by
      refine ⟨r+y,(X.fit _).add_mem (cmp.inside _ hr) hy',?_⟩
      rw [he] at ei
      change Z.d q + r = v-y at ei
      have es : Z.d (Z.d q) = 0 := Z.sq (n+2) q ((D.full H U.total).small _ hg)
      have d := congrArg Z.d ei
      rw [map_add,es,zero_add,map_sub,show Z.d v = z from he] at d
      change Z.d (r+y) = z
      rw [map_add,d,sub_add_cancel]
    exact (into inc).onBounds _ (cmp.inject hn h₀ b)

theorem compact_comparison (H : J → AddSubgroup (FreeAbelianGroup W)) (h : D.Allows U.total)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (low : Basis.AcyclicBelow (ordinary E).complex p) :
    Computes (core W M U.total) (D.full H U.total) p :=
  ⟨D.core_full H h,fun n hn =>
    ⟨((into (D.core_full H h)).map_injective_iff n).mpr (fun _ hz hb =>
      full_injective h tail low hn hz hb),
      ((into (D.core_full H h)).map_surjective_iff n).mpr (fun _ hz =>
        full_onto h tail low hn hz)⟩⟩

end HaefligerThurston.FiniteSlot.System
