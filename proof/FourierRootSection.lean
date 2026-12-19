import FourierRootAdmission
/-!
# The inverse chart embeds every simultaneous strip simplex in the initial direction complex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open ThinArray
open Motion
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model
open Fourier.Vertical
variable [DecidableEq ι] [Nonempty ι] {X : Stage ι I}
    {a : Weight I} {w : Witness a} {d : X.allowed} {f : I→Plot (Space ι) n}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {q : Charts I (Space ι) F}

omit [Nonempty ι] [FiniteDimensional ℝ F] in
lemma strip_over (b : Aligned q d.val.axis) {v : I→Plot (ℝ × F) n} (e : PlotOver w v) :
    Strip d w (fun i => changed (q.frame i).symm (v i)) := by
  obtain ⟨T,h,k⟩ := e.supports
  have l : T≤q.C*T := le_mul_of_one_le_left h q.ample
  refine ⟨q.C*T,h.trans l,Eventually.of_forall ?_⟩
  intro i t z a
  have u : q.frame i z∈box ℝ F (w.val i) T := by
    by_contra m
    apply a
    change (q.frame i).symm ((v i).val t • q.frame i z)=z
    rw [show (v i).val t • q.frame i z=q.frame i z from k i t _ m,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [box_iff] at u
  have m : ‖q.frame i z‖≤T := by
    rw [Prod.norm_def]
    exact max_le (u.1.trans (mul_le_of_le_one_left h
      (exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))))) u.2
  constructor
  · have t := ((q.frame i).symm.toContinuousLinearMap.le_of_opNorm_le (q.back i) _).trans
      (mul_le_mul_of_nonneg_left m q.nn)
    exact ((congrArg norm ((q.frame i).symm_apply_apply z).symm).le).trans t
  rw [←X.first_coordinate d i z,←Receipt.normal_size (X:=X) (u:=d) b]
  exact u.1.trans (mul_le_mul_of_nonneg_left l (exp_pos _).le)

omit [FiniteDimensional ℝ F] in
lemma admit_strip (t : X.reserved=∅) (b : Aligned q d.val.axis)
    (v : Simplex a ℝ F n) :
    ∃ x : X.Entry a n, (X.directionTest a d).active.fits x ∧ ∀ i,
      FiniteSlot.ofCompact (changed (q.frame i).symm (v.val i))=x.slot i := by
  obtain ⟨w,e⟩ := v.property
  exact admitted t (Placement.Linear.Initial.varying_change (fun i => (q.frame i).symm)
    e.smooth (Receipt.moderate q w _ q.back) (Receipt.moderate q w _ q.out)
    (Eventually.of_forall (fun _ => le_rfl))) (strip_over b e)

def write (q : Charts I (Space ι) F) :
    (I→(ordinary (ℝ × F)).A) →+ (I→(FiniteSlot.model (Space ι)).A) :=
  AddMonoidHom.pi (fun i => ((Receipt.embed _).linear.comp (linearMap (q.frame i).symm).linear).comp
    (Pi.evalAddMonoidHom _ i))

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] in
lemma write_val (z : I→(ordinary (ℝ × F)).A) (i : I) :
    write q z i=(Receipt.embed _).linear ((linearMap (q.frame i).symm).linear (z i)) := rfl

lemma label (e : X.reserved=∅) (h : Aligned q d.val.axis) (v : Simplex a ℝ F n) :
    write q ((slots a ℝ F).eval (red (M:=family a ℝ F) v)) ∈ (X.directionSlots a d).Q.chain n := by
  obtain ⟨x,b,t⟩ := admit_strip e h v
  refine ⟨red (M:=X.modelOf a) x,(X.directionTest a d).source_red b,?_⟩
  funext i
  change (X.full a).evaluate (red (M:=X.modelOf a) x) i=_
  rw [Receipt.recover_slot _ i _ (t i),write_val]
  change _=(Receipt.embed _).linear ((linearMap _).linear
    ((Placement.Linear.evaluate a ℝ F i).linear (red (M:=family a ℝ F) v)))
  rw [(Placement.Linear.evaluate a ℝ F i).linear_red,(linearMap (q.frame i).symm).linear_red]
  rfl

lemma in_grade (e : X.reserved=∅) (h : Aligned q d.val.axis)
    {z : I→(ordinary (ℝ × F)).A} (k : z∈(slots a ℝ F).Q.chain n) :
    write q z∈(X.directionSlots a d).Q.chain n := by
  obtain ⟨v,b,rfl⟩ := k
  apply map_of_span (f:=(write q).comp (slots a ℝ F).eval) _ b
  rintro _ ⟨v,rfl⟩
  exact label e h v


end HaefligerThurston.Fourier.Root
