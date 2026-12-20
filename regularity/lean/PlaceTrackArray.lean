import PlaceTrajectory

/-!
# Genuine simultaneous motion in the array complex

The entire prism, including its side faces, uses a common witness.
For address changes the joint compact-time estimates supply exactly
the required trajectory data.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid Shifts ThinArray AffinePlot Set Filter
open AffinePlot.Prism (time stamp point base liftFace)
open scoped ContDiff

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {w : Witness a} {n m : ℕ}

namespace Trajectory
variable {p : I → ℝ → Diff (D × P)} (h : Trajectory a p)

lemma valid (h : Trajectory a p) (σ : Simplex a D P n) (v : Fin (m+1) → Mark n) :
    ∃ u : Witness a, PlotOver u (fun i => h.walk (σ.val i) i v) := by
  obtain ⟨w,q,R,hq,hr,he⟩ := h.rapid
  obtain ⟨z,hz⟩ := σ.property
  let u := w.meet z
  have hx : PlotOver u σ.val := hz.relax (w.right z)
  have ha : Varying w (fun i t => p i (time v t)) := by
    have hf := hq.field.pre ((stamp v).prodMap (ContinuousLinearMap.id ℝ (D × P)))
    refine ⟨_,hf,?_⟩
    filter_upwards [he] with i hi
    intro t x
    rw [hi.1]
    rfl
  have hu : Varying u (fun i t => p i (time v t)) := Extension.relax ha (w.left z)
  have hv := varying_mul hu (hx.smooth.pull (base v))
  obtain ⟨T,ht,hT⟩ := hx.supports
  refine ⟨u,plot_from_tail (hv.normalized (fun i =>
    Stairs.admits_product (h.admissible v i) ((σ.val i).smooth.pull (base v))))
    (hr.trans (le_max_left R T)) ?_⟩
  filter_upwards [he] with i hi
  have e (t : Point m) : Fixes (box D P (u.val i) (max R T))
      (p i (time v t) * (σ.val i).val (point v t)) :=
    (fixes_le (hi.2 _) (box_le (w.left z i) hr (le_max_left ..))).mul
      (fixes_le (hT i _) (box_le le_rfl ht (le_max_right ..)))
  exact fun t => (e t).mul (e _).inv

def simultaneousWalk (σ : Simplex a D P n) (v : Fin (m+1) → Mark n) : Simplex a D P m :=
  ⟨_,h.valid σ v⟩

def action (h : Trajectory a p) : Model.Map (family a D P) (family a D P) where
  f x := h.simultaneousWalk x high
  based n := by
    apply Simplex.ext
    intro i
    exact (h.walk_high Plot.constant i).trans (translate_base _)
  pull x v := by
    apply Simplex.ext
    intro i
    exact (h.walk_high ((x.val i).pull (corner ∘ v)) i).trans
      (((translate_pull (p i 1) (x.val i) (corner ∘ v)).symm).trans
        (congrArg (fun σ => Plot.pull σ (corner ∘ v)) (h.walk_high (x.val i) i).symm))

lemma action_val (x : Simplex a D P n) (i : I) :
    (h.action.f x).val i = Stairs.transport (p i 1) (x.val i) :=
  h.walk_high _ _

def track (h : Trajectory a p) : Track h.action where
  walk x v := h.simultaneousWalk x v
  face x v j := Simplex.ext (fun i => h.walk_face (x.val i) i v j)
  side x j v := Simplex.ext (fun i => h.walk_side (x.val i) i j v)
  start x := Simplex.ext (fun i => h.walk_low (x.val i) i)
  finish _ := rfl

end Trajectory

lemma joint_coordinates {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (e : E ≃L[ℝ] F) {p : I → ℝ → Diff E} (h : Joint w.val p) :
    Joint w.val (fun i t => linearChange e (p i t)) := by
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  obtain ⟨G,hG,hc⟩ := h
  refine ⟨fun i => linearChange L (G i),vary_both _ w.nonneg hG
    (Moderate.const _ (norm_nonneg _)) (Moderate.const _ (norm_nonneg _)),?_⟩
  intro i t x
  change L (G i • (t,e.symm x)) = (t,e (p i t • e.symm x))
  rw [hc i]
  rfl

theorem from_journey {d : I → ℝ} {K c : ℝ} {p : I → ℝ → Diff (Placement.Space D P)}
    (h : Journey w.val d K c p) :
    Trajectory a (fun i t => linearChange (regroup D P) (p i t)) := by
  have hj := joint_coordinates (w:=w) (regroup D P) h.regular
  refine ⟨fun i => by rw [h.start,map_one],?_,w,_,|K|+5,hj,by positivity,?_⟩
  · intro i
    obtain ⟨G,_,he⟩ := hj
    obtain ⟨R,hr⟩ := Rapid.support (G i)
    exact ⟨R,univ,isOpen_univ,subset_univ _,fun _ _ => (he i).bound hr _,
      fun _ _ => (he i).smooth.contDiffAt⟩
  · exact Eventually.of_forall (fun i => ⟨rfl,fun t =>
      fixes_linear (regroup D P) (h.support i t) (fun _ hz => hz)⟩)

end HaefligerThurston.Placement.Linear
