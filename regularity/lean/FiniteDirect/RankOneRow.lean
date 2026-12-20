import FiniteDirect.Order
import FiniteDirect.RankOneRoute
import FiniteDirect.GermStringsLow

/-! A framed edge is continuously specified by a germ and its initial frame. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open Nerve
open scoped Topology unitInterval

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

abbrev Mark (n : ℕ) := Arrow (Model n) × MatrixAt n

def withFrame (s : Strings (Model n) m) (M : MatrixAt n) : FramedString n m where
  str := s
  M i := derivative (s.val.2 0 i) * M
  frame i j := by
    have h : derivative (s.val.2 0 j) =
        derivative (s.val.2 i j) * derivative (s.val.2 0 i) :=
      Units.ext (product_linear (s.property.product 0 i j))
    rw [← mul_assoc,←h]

def row (p : Mark n) := withFrame ((oneArrow (Model n)).symm p.1) p.2

lemma row_arrow (p : Mark n) : (row p).str.val.2 0 1 = p.1 :=
  (oneArrow (Model n)).apply_symm_apply p.1

lemma row_M (p : Mark n) : (row p).M 0 = p.2 := by
  change derivative ((row p).str.val.2 0 0) * p.2 = p.2
  rw [(row p).str.property.identity,derivative_unit,one_mul]

lemma row_start (p : Mark n) : label (row p) 0 = (src p.1,p.2) := by
  exact Prod.ext (((row p).str.property.source 0 1).symm.trans
    (congrArg src (row_arrow p))) (row_M p)

lemma row_end (p : Mark n) : label (row p) 1 = (tgt p.1,derivative p.1 * p.2) := by
  exact Prod.ext (((row p).str.property.target 0 1).symm.trans
    (congrArg tgt (row_arrow p))) (congrArg (fun a => derivative a * p.2) (row_arrow p))

def mark (s : FramedString n 1) : Mark n := (s.str.val.2 0 1,s.M 0)

lemma row_mark (s : FramedString n 1) : row (mark s) = s := by
  have h : (oneArrow (Model n)).symm (s.str.val.2 0 1) = s.str :=
    (oneArrow (Model n)).symm_apply_apply s.str
  unfold row mark
  dsimp only
  rw [h]
  exact string_ext (fun _ => rfl) (fun _ _ => rfl) (s.frame 0)

lemma inverse_entry (s : Strings (Model n) m) (i j : IX m) :
    s.val.2 j i = inverse (s.val.2 i j) := by
  have h : (entry s i j).follow (entry s j i) =
      (entry s i j).follow (entry s i j).rev := by
    rw [entry_product,Link.follow_rev]
    exact Link.ext (s.property.identity i)
  have e := congrArg ((entry s i j).ratio) h
  rw [Link.ratio_follow,Link.ratio_follow] at e
  exact congrArg Link.val e

lemma row_str_cont (n : ℕ) : Continuous (fun p : Mark n => (row p).str) :=
  (oneArrow (Model n)).symm.continuous.comp continuous_fst

lemma row_M_cont (i : IX 1) : Continuous (fun p : Mark n => (row p).M i) := by
  have h := (continuous_apply i).comp
    ((continuous_apply (0 : IX 1)).comp (row_str_cont n).subtype_val.snd)
  exact (continuous_derivative.comp h).mul continuous_snd

lemma row_label_cont (i : IX 1) : Continuous (fun p : Mark n => label (row p) i) :=
  ((continuous_apply i).comp (row_str_cont n).subtype_val.fst).prodMk (row_M_cont i)

lemma row_edge_cont (n : ℕ) :
    Continuous (fun z : Mark n × I => side (row z.1) 0 1 z.2) :=
  arc_cont row (row_str_cont _) row_M_cont (continuous_const (y:=corner 0))
    (continuous_const (y:=corner 1))

end FiniteOrderTools.FiniteGerms.RankOne
