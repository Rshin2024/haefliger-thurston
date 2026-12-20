import FiniteDirect.Order
import FiniteDirect.FrameSheet

/-! A single Cʳ formula works on each germ of the moving strip. -/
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

namespace Sheet
variable (S : Sheet b δ) (h : Radius D δ)
variable {a j : IX m} {x : Edge k} {z : Model n}


def chart (S : Sheet b δ) (D : Registry b) (a : IX m) (x : Edge k) (z : Model n) :=
  (D.patch x).read a (S.eval x z)

omit [FiniteDirect.Regularity] in
private lemma zero_diff {Y : Type} [NormedAddCommGroup Y] (v : Y) (hp : 0 < δ) :
    ‖v-v‖ < δ := by rwa [sub_self,norm_zero]

include h in
lemma acceptable (x : Edge k) (hz : z ∈ (unitRegion n).K) :
    Good D x (S.eval x z) (vert n m) :=
  h x _ _ (S.bound x z hz) (zero_diff (vert n m) S.positive)

include h in
lemma valid (x : Edge k) (hz : z ∈ (unitRegion n).K) :
    (D.patch x).Valid (S.eval x z) :=
  (S.acceptable h x hz).valid _ (D.picked _)

include h in
lemma fixed_chart (ha : x ∈ interior (b.L a)) (hz : z ∈ (unitRegion n).K) :
    ∀ᶠ v : Edge k × Model n in 𝓝 (x,z), S.chart D a v.1 v.2 =
      (D.patch x).read a (S.eval v.1 v.2) := by
  have hc := S.acceptable h x hz
  have ht : Tendsto (fun v : Edge k × Model n => (S.eval v.1 v.2,vert n m))
      (𝓝 (x,z)) (𝓝 (S.eval x z,vert n m)) :=
    ((S.eval_cont.tendsto (x,z)).prodMk_nhds tendsto_const_nhds)
  have hs := ht.eventually hc.near
  filter_upwards [hs,continuousAt_fst.eventually (D.near_pick x),
    continuousAt_fst.eventually (b.near x)] with v hv hp hb
  have e := hv.agree (D.pick x) _ (D.picked _) hp
  exact (e.self_of_nhds (b.tighter hb (S.allowed _ _)) a (interior_subset ha)).1.symm

include h in
lemma ambient_formula (ha : x ∈ interior (b.L a)) (hz : z ∈ (unitRegion n).K) :
    ∃ g : Coord k × Model n → Model n,
      (∀ᶠ p in 𝓝 (x.val.val,z), ContDiffAt ℝ FiniteDirect.order g p) ∧
      ∀ᶠ p : Edge k × Model n in 𝓝 (x,z), g (p.1.val.val,p.2) = S.chart D a p.1 p.2 := by
  refine ⟨(D.patch x).read a ∘ S.ambient,?_,(S.fixed_chart h ha hz).mono fun _ r => r.symm⟩
  have he : (D.patch x).Valid (S.ambient (x.val.val,z)) := S.valid h x hz
  filter_upwards [S.ambient_smooth.continuous.continuousAt.eventually he.near] with p hp
  exact (hp.smooth a).comp p S.ambient_smooth.contDiffAt

include h in
lemma overlap (ha : x ∈ interior (b.L a)) (hj : x ∈ interior (b.L j))
    (hz : z ∈ (unitRegion n).K) :
    ∀ᶠ v : Edge k × Model n in 𝓝 (x,z),
      ((D.patch x).switch a j).map (S.chart D a v.1 v.2) = S.chart D j v.1 v.2 := by
  have hv : ∀ᶠ v : Edge k × Model n in 𝓝 (x,z), (D.patch x).Valid (S.eval v.1 v.2) :=
    S.eval_cont.continuousAt.eventually (S.valid h x hz).near
  filter_upwards [S.fixed_chart h ha hz,S.fixed_chart h hj hz,hv] with v hi hk he
  rw [hi,hk]
  exact he.change_read a j

def scale : FiniteGerms.GL (Model n) where
  val := S.c • (1 : Op n)
  inv := S.c⁻¹ • (1 : Op n)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change S.c • S.c⁻¹ • v = v
    exact smul_inv_smul₀ S.pos.ne' v
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    change S.c⁻¹ • S.c • v = v
    exact inv_smul_smul₀ S.pos.ne' v

lemma spatial (x : Edge k) (z : Model n) :
    HasFDerivAt (S.eval x) ((vert n m).comp S.scale.val) z :=
  ((vert n m).hasFDerivAt.comp z (f:=fun v => S.scale.val v)
    S.scale.val.hasFDerivAt).const_add (S.g (loc x))

include h in
lemma differential (a : IX m) (x : Edge k) (hz : z ∈ (unitRegion n).K) :
    fderiv ℝ (S.chart D a x) z =
      jet (D.patch x) a (S.eval x z) (vert n m) * S.scale.val := by
  have he := (((S.valid h x hz).smooth a).differentiableAt (by simp)).hasFDerivAt
  exact (he.comp z (f:=S.eval x) (S.spatial x z)).fderiv

include h in
lemma invertible (ha : x ∈ interior (b.L a)) (hz : z ∈ (unitRegion n).K) :
    IsUnit (fderiv ℝ (S.chart D a x) z) := by
  rw [S.differential h a x hz]
  exact ((S.acceptable h x hz).unit _ (D.picked _) _ (interior_subset ha)).mul S.scale.isUnit

end Sheet

end Front
end FiniteOrderTools.FiniteGerms
