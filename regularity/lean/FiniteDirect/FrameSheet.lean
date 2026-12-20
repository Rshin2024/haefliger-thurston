import FiniteDirect.Order
import FiniteDirect.FrameApprox
import FiniteDirect.FrameSegment
import FiniteDirect.AboveData
import FiniteDirect.BoxBrick
import FiniteDirect.GermBall

/-!
# A parameter thickening over a closed simplex boundary

A Cʳ ambient approximation suffices here. The added spatial
coordinate is scaled by a uniform factor so the entire spatial cube
remains in the domain covered by the anchored inverses.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Hur.SphereGlue
open FiniteTransport (Parameters)
open FiniteTransport.Box (unitRegion unit_compact unit_origin)
variable {k : ℕ} {d : FramedCover n m (Edge k)} {b : Buffer d} {δ : ℝ}
    {D : Registry b}

abbrev Coord (k : ℕ) := Parameters (k+1)

def loc (x : Edge k) : Coord k := x.val.val

omit [FiniteDirect.Regularity] in
lemma loc_cont (k : ℕ) : Continuous (loc (k:=k)) :=
  continuous_subtype_val.comp continuous_subtype_val

omit [FiniteDirect.Regularity] in
lemma loc_injective (k : ℕ) : Function.Injective (loc (k:=k)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

structure Sheet (b : Buffer d) (δ : ℝ) where
  g : Coord k → Param n m
  smooth : ContDiff ℝ FiniteDirect.order g
  permission : ∀ x, b.Permitted x (g (loc x))
  c : ℝ
  pos : 0 < c
  bound : ∀ x : Edge k, ∀ z ∈ (unitRegion n).K,
    ‖g (loc x) + vert n m (c • z) - central d x‖ < δ

namespace Sheet

lemma exists_sheet (b : Buffer d) (hδ : 0 < δ) : Nonempty (Sheet b δ) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  obtain ⟨g,hg,hp,hs⟩ := ambient_parameters b loc (loc_cont k) (loc_injective k) (half_pos hδ)
  obtain ⟨A,hA⟩ := (unit_compact n).exists_bound_of_continuousOn
    (f:=fun z => z) continuousOn_id
  let c := (δ/2) / (|A|+1)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨⟨g,hg,hp,c,cp,?_⟩⟩
  intro x z hz
  have hc : ‖vert n m (c • z)‖ < δ/2 := by
    change ‖((0 : Coef n m),c • z)‖ < _
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,Real.norm_of_nonneg cp.le]
    have e : ‖z‖ < |A|+1 := (hA z hz).trans_lt (lt_add_of_le_of_pos (le_abs_self A) zero_lt_one)
    exact (mul_lt_mul_of_pos_left e cp).trans_eq (div_mul_cancel₀ _ (by positivity))
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hs x) hc).trans_eq (add_halves δ))

variable (S : Sheet b δ)

def ambient (p : Coord k × Model n) : Param n m :=
  S.g p.1 + vert n m (S.c • p.2)

def eval (x : Edge k) (z : Model n) := S.ambient (loc x,z)

lemma ambient_smooth : ContDiff ℝ FiniteDirect.order S.ambient :=
  (S.smooth.comp contDiff_fst).add ((vert n m).contDiff.comp
    ((contDiff_const (c:=S.c)).smul contDiff_snd))

lemma eval_cont : Continuous (fun p : Edge k × Model n => S.eval p.1 p.2) :=
  S.ambient_smooth.continuous.comp
    (((loc_cont _).comp continuous_fst).prodMk continuous_snd)

lemma eval_zero (x : Edge k) : S.eval x 0 = S.g (loc x) := by
  simp only [eval,ambient,smul_zero,map_zero,add_zero]

lemma allowed (x : Edge k) (z : Model n) : b.Permitted x (S.eval x z) :=
  (S.permission x).add (Buffer.Permitted.right _ x _)

include S in
lemma positive : 0 < δ := by
  let x : Edge k := ⟨stdSimplex.vertex 0,1,by
    exact Pi.single_eq_of_ne (by simp : (1:Fin (k+2)) ≠ 0) (1:ℝ)⟩
  exact lt_of_le_of_lt (norm_nonneg _) (S.bound x 0 (unit_origin _))

omit [FiniteDirect.Regularity] in
private lemma zero_diff {Y : Type} [NormedAddCommGroup Y] (a : Y) (hp : 0 < δ) :
    ‖a-a‖ < δ := by rwa [sub_self,norm_zero]

def aim : Aim b δ where
  Q x := S.g (loc x)
  T _ := vert n m
  cQ := S.smooth.continuous.comp (loc_cont _)
  cT := continuous_const
  perm := S.permission
  directions := Buffer.Permitted.right b
  small x := by
    have e : ‖S.eval x 0 - central d x‖ < δ := S.bound x 0 (unit_origin n)
    rwa [S.eval_zero] at e
  errors _ := zero_diff (vert n m) S.positive

end Sheet

end Front
end FiniteOrderTools.FiniteGerms
