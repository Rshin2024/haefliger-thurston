import Disproof.GProduct
import FiniteDirect.BoxSlabFill

/-! Split at a common blank level and reassemble each side with zero on the other. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteTransport Box Plaque

variable {n k m : ℕ}

section Inverse
variable {R L H : Region n} {r : Fin n} {t : ℝ} (d : Divides R L H r t)

private def glueSides : Strip.Map ((obj L).prod (obj H)) (obj R) where
  app {k} p := (d.surj k p).choose
  natural v p := by
    apply d.inj _
    rw [(d.surj _ _).choose_spec, d.sides.natural, (d.surj _ _).choose_spec]

private lemma sides_glue (p : ((obj L).prod (obj H)).simplex k) :
    d.sides.app ((glueSides d).app p) = p :=
  (d.surj _ p).choose_spec

private lemma glue_sides (x : (obj R).simplex k) :
    (glueSides d).app (d.sides.app x) = x :=
  d.inj _ (sides_glue d _)

private lemma glue_left (p : ((obj L).prod (obj H)).simplex k) :
    Box.EqOn L (rep ((glueSides d).app p)) (rep p.1) := by
  have he : d.left.proj ((glueSides d).app p) = p.1 :=
    congrArg Prod.fst (sides_glue d p)
  exact (d.left.rep_eq _).symm.trans ((Box.eq_iff _ _).mp he)

private lemma glue_right (p : ((obj L).prod (obj H)).simplex k) :
    Box.EqOn H (rep ((glueSides d).app p)) (rep p.2) := by
  have he : d.right.proj ((glueSides d).app p) = p.2 :=
    congrArg Prod.snd (sides_glue d p)
  exact (d.right.rep_eq _).symm.trans ((Box.eq_iff _ _).mp he)

private lemma base_zero (R : Region n) (k : ℕ) :
    (obj R).base (Box.zero R 0) k = Box.zero R k :=
  pull_zero R (fun _ : V k => (0 : V 0))

private lemma unique_vertex (R : Region n) (x : (obj R).simplex 0) :
    x = Box.zero R 0 := by
  obtain ⟨a,ha⟩ := reduced R
  exact (ha x).trans (ha _).symm

end Inverse

variable (D : Slab n) {l b u : ℝ}
local notation "Whole" => (D.region l u True True ∅)
local notation "Marked" => (D.region l u True True (singleton b))
local notation "Below" => (D.region l b True True ∅)
local notation "Above" => (D.region b u True True ∅)
local notation "Pieces" => (Obj.prod (obj Below) (obj Above))
local notation "AtCut" => (gap Whole (Slab.r D) b)

omit [FiniteDirect.Regularity] in
private lemma cut_divides (hl : l < b) (hu : b < u) :
    Divides Marked Below Above D.r b := by
  have hL : Slab.lower b {b} = ∅ := by
    ext x
    simp [Slab.in_lower]
    exact fun e => e.ge
  have hH : Slab.upper b {b} = ∅ := by
    ext x
    simp [Slab.in_upper]
    exact fun e => e.le
  have h := D.divide True True (Finset.mem_singleton_self b) hl hu
  rw [hL,hH] at h
  exact h

omit [FiniteDirect.Regularity] in
private lemma forget_level (l b u : ℝ) :
    Box.Sub (D.region l u True True ∅) (D.region l u True True {b}) := by
  refine ⟨fun _ h => h, ?_⟩
  rintro x ⟨hx,hs|hl|hu|he⟩
  · exact ⟨hx,.inl hs⟩
  · exact ⟨hx,.inr (.inl hl)⟩
  · exact ⟨hx,.inr (.inr (.inl hu))⟩
  · exact False.elim (Finset.notMem_empty _ he)

private lemma valid_marked (v : (AtCut).obj.simplex k) :
    Valid Marked (rep v.val) := by
  refine ⟨(valid v.val).chart, ?_⟩
  rintro s x ⟨hx,hs|hl|hu|hc⟩
  · exact (valid v.val).fixed s x ⟨hx,.inl hs⟩
  · exact (valid v.val).fixed s x ⟨hx,.inr (.inl hl)⟩
  · exact (valid v.val).fixed s x ⟨hx,.inr (.inr (.inl hu))⟩
  · exact v.property s x hx (Finset.mem_singleton.mp hc)

private def markLevel (l b u : ℝ) :
    Strip.Map (gap (D.region l u True True ∅) D.r b).obj
      (obj (D.region l u True True {b})) where
  app v := ofData _ (rep v.val) (valid_marked D v)
  natural t v := by
    change ofData _ (rep (pull t v.val)) _ =
      pull t (ofData _ _ (valid_marked D v))
    rw [pull_ofData]
    exact ofData_eq.mpr (fun s x hx => rep_pull t v.val s x hx)

variable (hl : l < b) (hu : b < u)

private def cutPieces : Strip.Map (AtCut).obj Pieces :=
  (cut_divides D hl hu).sides.comp (markLevel D l b u)

private def joinPieces : Strip.Map Pieces (obj Whole) :=
  (forget_level D l b u).map.comp (glueSides (cut_divides D hl hu))

def cutLeft : Strip.Map (AtCut).obj (obj Whole) :=
  (joinPieces D hl hu).comp ((Strip.Map.left (obj Below) (Y := obj Above)
    (Box.zero Above 0)).comp ((Strip.Map.first (obj Below) (obj Above)).comp (cutPieces D hl hu)))

def cutRight : Strip.Map (AtCut).obj (obj Whole) :=
  (joinPieces D hl hu).comp ((Strip.Map.right (X := obj Below) (Box.zero Below 0)
    (obj Above)).comp ((Strip.Map.second (obj Below) (obj Above)).comp (cutPieces D hl hu)))

private lemma join_left (p : (Pieces).simplex k) :
    Box.EqOn Below (rep ((joinPieces D hl hu).app p)) (rep p.1) := by
  let d := cut_divides D hl hu
  refine Box.EqOn.trans (U := rep ((glueSides d).app p)) ?_ (glue_left d p)
  intro s x hx
  exact (forget_level D l b u).rep_eq _ s x (d.left.domain hx)

private lemma join_right (p : (Pieces).simplex k) :
    Box.EqOn Above (rep ((joinPieces D hl hu).app p)) (rep p.2) := by
  let d := cut_divides D hl hu
  refine Box.EqOn.trans (U := rep ((glueSides d).app p)) ?_ (glue_right d p)
  intro s x hx
  exact (forget_level D l b u).rep_eq _ s x (d.right.domain hx)

private lemma join_cut (v : (AtCut).obj.simplex k) :
    (joinPieces D hl hu).app ((cutPieces D hl hu).app v) = v.val := by
  let d := cut_divides D hl hu
  let f := forget_level D l b u
  change f.proj ((glueSides d).app (d.sides.app ((markLevel D l b u).app v))) = _
  rw [glue_sides]
  exact (f.of_data (valid_marked D v)).trans (ofData_rep v.val)

lemma cutLeft_below (v : (AtCut).obj.simplex k) (s : Δ k) (x : E n)
    (hx : x ∈ (Whole).K) (h : x D.r ≤ b) :
    Here (rep ((cutLeft D hl hu).app v)) (rep v.val) s x := by
  let p := (cutPieces D hl hu).app v
  have e : Box.EqOn Below (rep ((cutLeft D hl hu).app v))
      (rep p.1) :=
    join_left D hl hu (p.1,(obj Above).base (Box.zero Above 0) k)
  have e' := join_left D hl hu ((cutPieces D hl hu).app v)
  rw [join_cut] at e'
  exact (e.trans e'.symm) s x ⟨hx.1,hx.2.1,h⟩

lemma cutLeft_above (v : (AtCut).obj.simplex k) (s : Δ k) (x : E n)
    (hx : x ∈ (Whole).K) (h : b ≤ x D.r) :
    Here (rep ((cutLeft D hl hu).app v)) (constant n k) s x := by
  let p := (cutPieces D hl hu).app v
  have e : Box.EqOn Above (rep ((cutLeft D hl hu).app v))
      (rep ((obj Above).base (Box.zero Above 0) k)) :=
    join_right D hl hu (p.1,(obj Above).base (Box.zero Above 0) k)
  rw [base_zero] at e
  exact (e.trans (rep_zero _ _)) s x ⟨hx.1,h,hx.2.2⟩

lemma cutRight_below (v : (AtCut).obj.simplex k) (s : Δ k) (x : E n)
    (hx : x ∈ (Whole).K) (h : x D.r ≤ b) :
    Here (rep ((cutRight D hl hu).app v)) (constant n k) s x := by
  let p := (cutPieces D hl hu).app v
  have e : Box.EqOn Below (rep ((cutRight D hl hu).app v))
      (rep ((obj Below).base (Box.zero Below 0) k)) :=
    join_left D hl hu ((obj Below).base (Box.zero Below 0) k,p.2)
  rw [base_zero] at e
  exact (e.trans (rep_zero _ _)) s x ⟨hx.1,hx.2.1,h⟩

lemma cutRight_above (v : (AtCut).obj.simplex k) (s : Δ k) (x : E n)
    (hx : x ∈ (Whole).K) (h : b ≤ x D.r) :
    Here (rep ((cutRight D hl hu).app v)) (rep v.val) s x := by
  let p := (cutPieces D hl hu).app v
  have e : Box.EqOn Above (rep ((cutRight D hl hu).app v))
      (rep p.2) :=
    join_right D hl hu ((obj Below).base (Box.zero Below 0) k,p.2)
  have e' := join_right D hl hu ((cutPieces D hl hu).app v)
  rw [join_cut] at e'
  exact (e.trans e'.symm) s x ⟨hx.1,h,hx.2.2⟩

theorem cut_split (hd : D.BothEnds m) (z : (AtCut).obj.Ch (m+1))
    (hz : (AtCut).obj.d m z = 0) :
    ∃ w : (obj Whole).Ch (m+2), (obj Whole).d (m+1) w =
      (AtCut).incl.push _ z - (cutLeft D hl hu).push _ z - (cutRight D hl hu).push _ z := by
  let f := cutPieces D hl hu
  let g := joinPieces D hl hu
  have hc : (Pieces).d m (f.push _ z) = 0 := by rw [Strip.Map.d_push,hz,map_zero]
  obtain ⟨w,hw⟩ := product_split (D := obj Below) (E := obj Above)
    (Box.zero Below 0) (Box.zero Above 0) (unique_vertex Below) (unique_vertex Above)
    (hd _ _ hl) _ hc
  have he : g.push _ (f.push _ z) = (AtCut).incl.push _ z := by
    rw [← Strip.Map.push_comp]
    exact Strip.Map.push_congr (fun v => join_cut D hl hu v) z
  refine ⟨g.push _ w, ?_⟩
  rw [Strip.Map.d_push,hw,map_sub,map_sub,he,sub_right_comm]
  simp only [cutLeft,cutRight,Strip.Map.push_comp]
  rfl

end HTNegative.Reverse
