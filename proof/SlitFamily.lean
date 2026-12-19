import SlitArbitrary

/-!
# Vertical comparison on an arbitrary collection of physical strips

The background subgroup is arbitrary provided it contains the mark.
The nonempty exterior case uses only the selected-sheet condition
on the common support shape.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Family
open Rapid Filter Real Set Tail Tail.Bar Placement.Linear
open ThinArray.Internal.Comparison (Trivial)

variable {I J K E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (B : J → Coordinates I E (ℝ × P)) (U : Shape I E)
  {a : Weight I} {n p : ℕ}

def pieces (j : J) : Shape I E := (B j).strip.meet U

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma piece_zone (j : J) (w : Witness a) (R : ℝ) (i : I) (x : E) :
    x ∈ ((pieces B U j).solid a).zone w R i ↔
      ‖x‖ ≤ R ∧ ‖((B j).e i x).1‖ ≤ exp (-w.val i)*R ∧ x ∈ U.data.allows i (w.val i) R :=
  (B j).physical_zone U w R i x

abbrev mark (a : Weight I) := Shape.combined a (pieces B U)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
lemma mark_le (a : Weight I) : mark B U a ≤ U.mark a := by
  apply iSup_le
  intro j
  rw [pieces,Shape.mark_meet]
  exact inf_le_right

def Low (I P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (p : ℕ) : Prop := ∀ b : Weight I, Lower b (ℝ × P) Trivial p

lemma resolved (hp : 0 < p) (h : Low I P p) (a : Weight I) (j : J) :
    (pieces B U j).Resolved a p := ((B j).resolved hp h a).meet U

variable [Nonempty J]

theorem resolution (hp : 0 < p) (h : Low I P p) (a : Weight I) :
    Resolution ((Shape.ball I E).mark a) (mark B U a) p :=
  Shape.resolution hp (resolved B U hp h a)

theorem lower (hp : 0 < p) (h : Low I P p) (a : Weight I) :
    Vanishes (mark B U a) p := (resolution B U hp h a).lower

theorem cutoff (a : Weight I) : Discrete.Cutoff (mark B U a) :=
  Shape.cutoff (by decide : 0 < 1) (resolved B U (by decide : 0 < 1)
    (fun _ _ hn hl => False.elim (by omega)) a)

theorem single (hp : 0 < p) (h : Low I P p) (a : Weight I) (j : J) :
    Function.Bijective (rmap (Subgroup.inclusion (Shape.mark_le (pieces B U) j a)) p) :=
  Shape.into_union hp (resolved B U hp h a) j

theorem comparison (hp : 0 < p) (h : Low I P p) (a : Weight I) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (mark B U a) n) :=
  Shape.comparison hp (resolved B U hp h a) hn

theorem relative (hp : 0 < p) (h : Low I P p) (a : Weight I) (hn : n < p) :
    Subsingleton (Homology (Discrete.compact (mark B U a)) n) :=
  Discrete.compact_vanishes _ hp ((vanishes_iff _ _).mp (lower B U hp h a)) hn

variable {X : Subgroup (ambient a E)}

theorem restricted (hx : U.mark a ≤ X) (hp : 0 < p) (h : Low I P p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion ((mark B U a).subgroupOf X) n) :=
  restrict_comparison ((mark_le B U a).trans hx) (cutoff B U a)
    hp (lower B U hp h a) hn

theorem selected (hx : U.mark a ≤ X) {sheets : K → I → Set E}
    (hs : Selected (U.solid a) sheets) (j : K) (hp : 0 < p) (h : Low I P p) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected ((mark B U a).subgroupOf X)
      (fun k => (exterior a (sheets k)).mark.subgroupOf X)) n) :=
  restrict_selected ((mark_le B U a).trans hx) (hs.disjoint.mono_right (mark_le B U a))
    hp (lower B U hp h a) j hn

theorem comparison_two (a : Weight I) (hn : n ≤ 2) :
    Function.Bijective (Discrete.inclusion (mark B U a) n) :=
  comparison B U (by decide : 0 < 2) (fun _ => ThinArray.below_two _ _ _) a hn

end HaefligerThurston.ThinArray.Slit.Family
