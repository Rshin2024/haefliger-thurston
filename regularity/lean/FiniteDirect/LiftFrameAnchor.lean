import FiniteDirect.Order
import FiniteDirect.LiftFramePoint
import FiniteDirect.ReadCutGroup

/-!
# A cone based at a live cut

A single frame at a vertex determines the frames at every vertex of a
simplex, even at vertices of weight zero. These latter choices disappear
when one passes to the realization.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval Classical
open Hur ReadCut Filter

variable {m : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r s : ℝ} {t : S m} {i j : IX m}

def framesAt (a : Lists G m) (i : IX m) (g : G) : IX m → G :=
  fun j => a.val i j * g

omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDirect.Regularity] in
lemma ratios_framesAt (a : Lists G m) (i : IX m) (g : G) :
    ratios (framesAt a i g) = a := by
  apply Subtype.ext
  funext j l
  change (a.val i l * g) * (a.val i j * g)⁻¹ = a.val j l
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right,eq_comm]
  exact (eq_mul_inv_iff_mul_eq.mpr (a.property.product i j l).symm)

def localCone (t : S m) (a : Lists G m) (i : IX m) :
    C(G,C(I,(bar G).Space)) :=
  ⟨fun g => cone t (framesAt a i g),
    cone_cont.comp (continuous_const.prodMk
      (continuous_pi fun _ => continuous_const.mul continuous_id))⟩

omit [FiniteDirect.Regularity] in
lemma localCone_cont (i : IX m) :
    Continuous (fun p : S m × Lists G m => localCone p.1 p.2 i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let f : (S m × Lists G m) × G → S m × (IX m → G) :=
    fun p => (p.1.1,framesAt p.1.2 i p.2)
  refine cone_cont.comp (show Continuous f from ?_)
  refine (continuous_fst.comp continuous_fst).prodMk
    (show Continuous (fun p : (S m × Lists G m) × G => framesAt p.1.2 i p.2) from ?_)
  apply continuous_pi
  intro j
  change Continuous (fun p : (S m × Lists G m) × G => p.1.2.val i j * p.2)
  have c : Continuous (fun p : (S m × Lists G m) × G => p.1.2.val) :=
    (continuous_snd.comp continuous_fst).subtype_val
  have d : Continuous (fun p : (S m × Lists G m) × G => p.1.2.val i) :=
    (continuous_apply i).comp c
  exact ((continuous_apply j).comp d).mul continuous_snd

def selected (r : ℝ) (t : S m) (a : Lists G m) :
    C(G,C(I,(bar G).Space)) :=
  if ∃ i, At t r i then localCone t a (pick t r)
  else ContinuousMap.const _ (ContinuousMap.const _ ((bar G).point (neutral G 0)))

omit [FiniteDirect.Regularity] in
lemma selected_at (a : Lists G m) (h : At t r i) :
    selected r t a = localCone t a i := by
  rw [selected,ite_eq_left (show ∃ j, At t r j from ⟨i,h⟩),pick_eq h]

omit [FiniteDirect.Regularity] in
lemma selected_face (p : IX (m+1)) (a : Lists G (m+1)) :
    selected r (insert p t) a = selected r t (restrictG G p.succAbove a) := by
  by_cases e : ∃ i, At t r i
  · obtain ⟨i,h⟩ := e
    rw [selected_at _ ((at_insert p).mpr h),selected_at _ h]
    apply ContinuousMap.ext
    intro g
    exact cone_face (framesAt a (p.succAbove i) g) p t
  simp only [selected,exists_insert,ite_eq_right e]

def anchored (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : ℝ) (z : (bar G).Space) : C(G,C(I,(bar G).Space)) :=
  Quot.lift (fun p : (bar G).Pieces => selected r p.2.1 p.2.2)
    (by rintro _ _ h; cases h; exact selected_face _ _) z

omit [FiniteDirect.Regularity] in
lemma anchored_at (a : Lists G m) (h : At t r i) :
    anchored G r ((bar G).cell t a) = localCone t a i := selected_at a h

omit [FiniteDirect.Regularity] in
lemma anchored_cont {z : (bar G).Space} (h : Live (bar G) r z) :
    ContinuousAt (anchored G r) z := by
  apply continuousAt_cells (isOpen_live (bar G) r) _ h
  rintro k p ⟨i,hi⟩
  apply (localCone_cont i).continuousAt.congr_of_eventuallyEq
  have op := (at_open r i).preimage (continuous_fst (Y := Lists G k))
  filter_upwards [op.mem_nhds (x := p) hi] with q hq
  exact anchored_at q.2 hq

omit [FiniteDirect.Regularity] in
lemma anchored_start {z : (bar G).Space} (h : Live (bar G) r z) (g : G) :
    anchored G r z g 0 = z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,u,a⟩ := p
    obtain ⟨i,hi⟩ := h
    exact (congrArg (fun c => c g 0) (anchored_at a hi)).trans
      ((cone_zero u (framesAt a i g)).trans (congrArg ((bar G).cell u) (ratios_framesAt a i g)))

omit [FiniteDirect.Regularity] in
lemma anchored_end {z : (bar G).Space} (h : Live (bar G) r z) (g : G) :
    anchored G r z g 1 = (bar G).point (neutral G 0) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,u,a⟩ := p
    obtain ⟨i,hi⟩ := h
    exact (congrArg (fun c => c g 1) (anchored_at a hi)).trans (cone_one u _)

omit [FiniteDirect.Regularity] in
lemma anchored_change {z : (bar G).Space} (h : Live (bar G) r z)
    (k : Live (bar G) s z) (g : G) :
    anchored G s z (edge G r s z * g) = anchored G r z g := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨m,u,a⟩ := p
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    change anchored G s ((bar G).cell u a) (edge G r s ((bar G).cell u a) * g) =
      anchored G r ((bar G).cell u a) g
    erw [anchored_at a hj,anchored_at a hi,edge_cell a hi hj]
    apply congrArg (cone u)
    funext l
    change a.val j l * (a.val i j * g) = a.val i l * g
    rw [←mul_assoc,← a.property.product]

end FiniteOrderTools.FiniteGerms.LiftFrame
