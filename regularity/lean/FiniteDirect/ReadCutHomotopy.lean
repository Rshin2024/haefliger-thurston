import FiniteDirect.Order
import FiniteDirect.ReadCutEnds

/-!
# Homotoping a framed family to its finite realization

Inactive labels can be changed freely. Locally one fixed redirection
makes every cut live and leaves all positive weights unchanged.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut.Family
open scoped Topology unitInterval
open Filter

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
variable (A : Family n X) (R : Weighting A.b m)

def track (q : IX m → IX m) (y : I × X) : Framed n :=
  move (R.r ∘ q) (A.b y.2) ((A.F y.2).M (R.r (q 0))) y.1 (R.w y.2)

variable {q p : IX m → IX m} {x : X} {y : I × X}

lemma ready (h : (A.cover R).Selects q x) : Ready (R.r ∘ q) (A.b x) :=
  fun i => (h i).1

lemma track_zero (h : (A.cover R).Selects q x) :
    A.track R q (0,x) = A.point x :=
  move_zero (A.ready R h) (A.F x) (R.w x)

lemma track_one (h : (A.cover R).Selects q x) :
    A.track R q (1,x) = (A.cover R).realize x := by
  rw [(A.cover R).realize_eq x _ ((A.cover R).selected_matches q x h)]
  exact move_one (A.ready R h) _ (R.w x) _
    (fun _ => rfl) (fun _ _ => rfl) (fun i => A.agrees (h 0).1 (h i).1)

lemma track_continuous (h : (A.cover R).Selects q y.2) :
    ContinuousAt (A.track R q) y := by
  let g : I × X → Axes n := fun v => (A.F v.2).M (R.r (q 0))
  have hg : ContinuousAt g y :=
    (((A.cover R).cM (q 0)).continuousAt
      (((A.cover R).isOpen (q 0)).mem_nhds (h 0).1)).comp continuous_snd.continuousAt
  have hc : ContinuousAt (fun v : I × X => (A.b v.2,g v,v.1,R.w v.2)) y :=
    (A.b.continuous.comp continuous_snd).continuousAt.prodMk
      (hg.prodMk (continuous_fst.continuousAt.prodMk
        (R.w.continuous.comp continuous_snd).continuousAt))
  exact (move_continuous (A.ready R h) (g y,y.1,R.w y.2)).comp
    (f := fun v : I × X => (A.b v.2,g v,v.1,R.w v.2)) hc

lemma track_congr (h : (A.cover R).Selects q y.2) (e : (A.cover R).Selects p y.2) :
    A.track R q y = A.track R p y :=
  move_congr (A.ready R h) (A.ready R e) _
    (fun j hj => congrArg R.r (((h j).2 hj).trans ((e j).2 hj).symm))
    (A.agrees (h 0).1 (e 0).1)

def index (x : X) : IX m → IX m := ((A.cover R).choose x).choose

lemma selects (x : X) : (A.cover R).Selects (A.index R x) x :=
  ((A.cover R).choose x).choose_spec.self_of_nhds

def deform (y : I × X) : Framed n := A.track R (A.index R y.2) y

lemma continuous_deform : Continuous (A.deform R) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨q,hq⟩ := (A.cover R).choose y.2
  apply (A.track_continuous R (y := y) hq.self_of_nhds).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hq] with v hv
  exact A.track_congr R (A.selects R v.2) hv

def deformation : A.point.Homotopy (A.cover R).realize :=
  ⟨⟨A.deform R,A.continuous_deform R⟩,
    fun x => A.track_zero R (A.selects R x),
    fun x => A.track_one R (A.selects R x)⟩

theorem finite [CompactSpace X] [T2Space X] :
    ∃ m, ∃ d : FramedCover n m X, A.point.Homotopic d.realize := by
  obtain ⟨m,⟨R⟩⟩ := finite_weights A.b
  exact ⟨m,A.cover R,⟨A.deformation R⟩⟩

end FiniteOrderTools.FiniteGerms.ReadCut.Family
