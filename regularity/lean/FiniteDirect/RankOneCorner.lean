import FiniteDirect.Order
import FiniteDirect.RankOneSimplex
import Mathlib.Tactic.FinCases

/-! Vertices and oriented sides, using only increasing injections in the fat realization. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open Hur ReadCut
open scoped Topology unitInterval

abbrev MatrixAt (n : ℕ) := FiniteGerms.GL (Model n)
abbrev Label (n : ℕ) := Model n × MatrixAt n

variable {n m k : ℕ}

lemma string_ext {s t : FramedString n m}
    (v : ∀ i, s.str.val.1 i = t.str.val.1 i)
    (e : ∀ i j, s.str.val.2 i j = t.str.val.2 i j)
    (d : ∀ i, s.M i = t.M i) : s = t := by
  have a : s.str = t.str := Subtype.ext (Prod.ext (funext v) (funext fun i => funext (e i)))
  have b : s.M = t.M := funext d
  cases s
  cases t
  congr

def label (s : FramedString n m) (i : IX m) : Label n := (s.str.val.1 i,s.M i)

def frozen (v : Label n) (m : ℕ) : FramedString n m where
  str := atVertex v.1 m
  M _ := v.2
  frame _ _ := (congrArg (· * v.2) (derivative_unit _)).trans (one_mul v.2)

def showV (v : Label n) := (frozen v 0).point (corner 0)

lemma showV_cont (n : ℕ) : Continuous (showV (n:=n)) := by
  apply FramedString.continuous_point (fun v => frozen v 0) (fun _ => corner 0)
  · apply Continuous.subtype_mk
    exact (continuous_pi fun _ => continuous_fst).prodMk
      (continuous_pi fun _ => continuous_pi fun _ => continuous_unit.comp continuous_fst)
  · exact fun _ => continuous_snd
  exact continuous_const

omit [FiniteDirect.Regularity] in
lemma corner_coord {f : IX k → IX m} (h : StrictMono f) (i j : IX k) :
    (corner (f i)).val (f j) = (corner i).val j := by
  simp [Pi.single_apply,h.injective.eq_iff]

lemma show_corner (s : FramedString n m) (i : IX m) :
    s.point (corner i) = showV (label s i) := by
  let f := fun _ : IX 0 => i
  have h : StrictMono f := by intro a b e; change a.val < b.val at e; omega
  have e : ReadCut.restrict f s = frozen (label s i) 0 :=
    string_ext (fun _ => rfl) (fun _ _ => s.str.property.identity i) (fun _ => rfl)
  exact (point_restrict h (corner_coord h 0) s).trans (congrArg (fun p => p.point (corner 0)) e)

def ray (s : FramedString n m) (i : IX m) (w : S m) :
    Path (showV (label s i)) (s.point w) :=
  (arc s (corner i) w).cast (show_corner s i).symm rfl

def side (s : FramedString n m) (i j : IX m) :
    Path (showV (label s i)) (showV (label s j)) :=
  (arc s (corner i) (corner j)).cast (show_corner s i).symm (show_corner s j).symm

lemma ray_triangle (s : FramedString n m) (i j : IX m) (w : S m) :
    ((side s i j).trans (ray s j w)).Homotopic (ray s i w) :=
  arc_triangle s (corner i) (corner j) w

lemma side_triangle (s : FramedString n m) (i j k : IX m) :
    ((side s i j).trans (side s j k)).Homotopic (side s i k) :=
  arc_triangle s (corner i) (corner j) (corner k)

lemma side_restrict (s : FramedString n m) {f : IX k → IX m} (h : StrictMono f)
    (i j : IX k) :
    side s (f i) (f j) = side (ReadCut.restrict f s) i j := by
  apply Path.ext
  funext t
  change s.point (lerp (corner (f i)) (corner (f j)) t) =
    (ReadCut.restrict f s).point (lerp (corner i) (corner j) t)
  apply point_restrict h
  intro l
  rw [lerp_val,lerp_val,corner_coord h,corner_coord h]

def two (i j : IX m) : IX 1 → IX m := Fin.cases i (fun _ => j)

omit [FiniteDirect.Regularity] in
lemma two_strict {i j : IX m} (h : i < j) : StrictMono (two i j) := by
  intro x y e
  fin_cases x <;> fin_cases y
  · exact (lt_irrefl _ e).elim
  · exact h
  · exact False.elim ((by decide : ¬(1 : Fin 2) < 0) e)
  exact (lt_irrefl _ e).elim

end FiniteOrderTools.FiniteGerms.RankOne
