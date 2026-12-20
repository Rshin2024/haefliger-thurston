import Disproof.GClip
import Disproof.GSplit
import FiniteDirect.PlaqueGlobal
import FiniteDirect.StripSupport

/-!
# Additivity of clipping at a blank intermediate level

The long clip has a lift to the subobject blank at the middle level.
Its two projections are the short clips, on the same integral chain.
Splitting that lifted cycle proves additivity modulo boundaries.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteTransport.Box FiniteTransport.Plaque

private lemma lift_three {X Y Z : Obj} {k : ℕ}
    (F G H : X.Ch k →ₗ[ℤ] Y.Ch k) (A B C : Strip.Map Z Y) (z : X.Ch k)
    (h : ∀ x ∈ z.support, ∃ y : Z.simplex k,
      F (X.gen x) = Y.gen (A.app y) ∧ G (X.gen x) = Y.gen (B.app y) ∧
      H (X.gen x) = Y.gen (C.app y)) :
    ∃ w : Z.Ch k, A.push k w = F z ∧ B.push k w = G z ∧ C.push k w = H z := by
  classical
  have choice (x : X.simplex k) : ∃ v : Z.Ch k, x ∈ z.support →
      A.push k v = F (X.gen x) ∧ B.push k v = G (X.gen x) ∧ C.push k v = H (X.gen x) := by
    by_cases hx : x ∈ z.support
    · obtain ⟨y, ha, hb, hc⟩ := h x hx
      refine ⟨Z.gen y, fun _ => ?_⟩
      simp only [Strip.Map.push_gen]
      exact ⟨ha.symm, hb.symm, hc.symm⟩
    exact ⟨0, fun e => (hx e).elim⟩
  choose f hf using choice
  let L := Finsupp.linearCombination ℤ f
  have lift (T : Strip.Map Z Y) (U : X.Ch k →ₗ[ℤ] Y.Ch k)
      (e : ∀ x ∈ z.support, T.push k (f x) = U (X.gen x)) :
      T.push k (L z) = U z := by
    apply Obj.on_support ((T.push k).comp L) U z
    intro x hx
    simp only [LinearMap.comp_apply, L, Obj.gen, Finsupp.linearCombination_single, one_smul]
    exact e x hx
  exact ⟨L z, lift A F (fun x hx => (hf x hx).1),
    lift B G (fun x hx => (hf x hx).2.1), lift C H (fun x hx => (hf x hx).2.2)⟩

variable [FiniteDirect.Regularity] {n k m : ℕ} (D : Slab n) {l u a b c : ℝ}

private lemma clip_split_gen (hl : l < a) (hab : a < b) (hbc : b < c) (hu : c < u)
    (s : Germ (D.plain l u) k) (ha : Blank s D.r a) (hb : Blank s D.r b)
    (hc : Blank s D.r c) :
    ∃ v : (gap (D.region l u True True ∅) D.r b).obj.simplex k,
      clip D l u a c k ((obj (D.plain l u)).gen s) =
        (obj (D.region l u True True ∅)).gen v.val ∧
      clip D l u a b k ((obj (D.plain l u)).gen s) =
        (obj (D.region l u True True ∅)).gen
          ((cutLeft D (hl.trans hab) (hbc.trans hu)).app v) ∧
      clip D l u b c k ((obj (D.plain l u)).gen s) =
        (obj (D.region l u True True ∅)).gen
          ((cutRight D (hl.trans hab) (hbc.trans hu)).app v) := by
  obtain ⟨t, et, ht⟩ := clip_gen D hl (hab.trans hbc) hu s ha hc
  have hblank : Blank t D.r b := by
    intro p x hx he
    have hin : a < x D.r ∧ x D.r < c := by rw [he]; exact ⟨hab, hbc⟩
    exact ((ht p x hx).1 hin).trans (hb p x hx he)
  let v : (gap (D.region l u True True ∅) D.r b).obj.simplex k := ⟨t, hblank⟩
  refine ⟨v, et, ?_, ?_⟩
  · obtain ⟨t₁, e₁, h₁⟩ := clip_gen D hl hab (hbc.trans hu) s ha hb
    rw [e₁]
    apply congrArg ((obj (D.region l u True True ∅)).gen (k := k))
    apply (FiniteTransport.Box.eq_iff _ _).mpr
    intro p x hx
    by_cases hxb : x D.r < b
    · have e := cutLeft_below D (hl.trans hab) (hbc.trans hu) v p x hx hxb.le
      by_cases hax : a < x D.r
      · exact ((h₁ p x hx).1 ⟨hax, hxb⟩).trans
          (e.trans ((ht p x hx).1 ⟨hax, hxb.trans hbc⟩)).symm
      · exact ((h₁ p x hx).2 (fun h => hax h.1)).trans
          (e.trans ((ht p x hx).2 (fun h => hax h.1))).symm
    · exact ((h₁ p x hx).2 (fun h => hxb h.2)).trans
        (cutLeft_above D (hl.trans hab) (hbc.trans hu) v p x hx (le_of_not_gt hxb)).symm
  · obtain ⟨t₂, e₂, h₂⟩ := clip_gen D (hl.trans hab) hbc hu s hb hc
    rw [e₂]
    apply congrArg ((obj (D.region l u True True ∅)).gen (k := k))
    apply (FiniteTransport.Box.eq_iff _ _).mpr
    intro p x hx
    by_cases hbx : b < x D.r
    · have e := cutRight_above D (hl.trans hab) (hbc.trans hu) v p x hx hbx.le
      by_cases hxc : x D.r < c
      · exact ((h₂ p x hx).1 ⟨hbx, hxc⟩).trans
          (e.trans ((ht p x hx).1 ⟨hab.trans hbx, hxc⟩)).symm
      · exact ((h₂ p x hx).2 (fun h => hxc h.2)).trans
          (e.trans ((ht p x hx).2 (fun h => hxc h.2))).symm
    · exact ((h₂ p x hx).2 (fun h => hbx h.1)).trans
        (cutRight_below D (hl.trans hab) (hbc.trans hu) v p x hx (le_of_not_gt hbx)).symm

/-- Insert a blank intermediate level in a clipped cycle modulo a boundary. -/
theorem clip_add (h : D.BothEnds m) (hl : l < a) (hab : a < b) (hbc : b < c)
    (hu : c < u) (z : (obj (D.plain l u)).Ch (m+1))
    (ha : (gap (D.plain l u) D.r a).Support z)
    (hb : (gap (D.plain l u) D.r b).Support z)
    (hc : (gap (D.plain l u) D.r c).Support z)
    (hz : (obj (D.plain l u)).d m z = 0) :
    ∃ w : (obj (D.region l u True True ∅)).Ch (m+2),
      (obj (D.region l u True True ∅)).d (m+1) w =
        clip D l u a c (m+1) z - clip D l u a b (m+1) z - clip D l u b c (m+1) z := by
  let P := gap (D.region l u True True ∅) D.r b
  obtain ⟨v, ev, el, er⟩ := lift_three (clip D l u a c (m+1)) (clip D l u a b (m+1))
    (clip D l u b c (m+1)) P.incl (cutLeft D (hl.trans hab) (hbc.trans hu))
    (cutRight D (hl.trans hab) (hbc.trans hu)) z
    (fun s hs => clip_split_gen D hl hab hbc hu s (ha s hs) (hb s hs) (hc s hs))
  have hv : P.obj.d m v = 0 := by
    apply P.incl_injective m
    rw [← Strip.Map.d_push, ev, clip_d D hl (hab.trans hbc) hu z ha hc, hz, map_zero, map_zero]
  obtain ⟨w, hw⟩ := cut_split D (hl.trans hab) (hbc.trans hu) h v hv
  refine ⟨w, hw.trans ?_⟩
  rw [ev, el, er]

end HTNegative.Reverse
