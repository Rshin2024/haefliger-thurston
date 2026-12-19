import ThinInternalJoint
import ThinInternalClock
import ThinPlotDetection

/-!
# The smooth internal transport theorem

The simultaneous class is compared by evaluating every ordinary slot
and by reading a single discrete chain on the cofinite tail. The latter
uses the cancellation of copies in the fixed-rate group.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Metric Set AffinePlot Placement.Linear Tail
open scoped ContDiff

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {φ : I → Spatial (D × P)} {n p : ℕ}

namespace Motion

variable (h : Motion a φ)

lemma compare_chain (z : (family a D P).A) :
    evaluateAll (h.simplices.linear z) = Bar.push h.induce (evaluateAll z) := by
  apply Model.on_gen (f:=evaluateAll.comp h.simplices.linear)
    (g:=(Bar.push h.induce).comp evaluateAll)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.Map.linear_gen,evaluateAll,
    Model.extend_gen,Model.extend_gen,read_generator,read_generator]
  change Bar.gen (List.ofFn (vertices (h.simplices.f x))) = Bar.push h.induce
    (Bar.gen (List.ofFn (vertices x)))
  rw [Bar.push_gen,List.map_ofFn]
  rfl

theorem compare (z : (family a D P).complex.H p) :
    (comparison a D P).map p (h.simplices.chain.map p z) =
      Bar.rmap h.induce p ((comparison a D P).map p z) := by
  obtain ⟨v,rfl⟩ := (family a D P).complex.cls_surj _ z
  rw [Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls]
  exact congrArg ((tailComplex (tails a D P)).cls p) (Subtype.ext (h.compare_chain v.val))

lemma slot_chain (i : I) (z : (family a D P).A) :
    (Placement.Linear.evaluate a D P i).linear (h.simplices.linear z) =
      (φ i).ordinaryMap.linear ((Placement.Linear.evaluate a D P i).linear z) := by
  let f := Placement.Linear.evaluate a D P i
  apply Model.on_gen (f:=f.linear.comp h.simplices.linear) (g:=(φ i).ordinaryMap.linear.comp f.linear)
  intro k x
  simp only [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  rfl

theorem slot (i : I) (z : (family a D P).complex.H p) :
    (Placement.Linear.evaluate a D P i).chain.map p (h.simplices.chain.map p z) =
      (φ i).ordinaryMap.chain.map p ((Placement.Linear.evaluate a D P i).chain.map p z) := by
  obtain ⟨v,rfl⟩ := (family a D P).complex.cls_surj _ z
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((ordinary (D × P)).complex.cls p) (Subtype.ext (h.slot_chain i v.val))

theorem smooth_invariance (low : Lower a D P (p+1)) (ho : ∀ i, Reachable (φ i))
    (ht : ∀ z, Bar.rmap h.induce (p+1) z = z) (z : (family a D P).complex.H (p+1)) :
    h.simplices.chain.map (p+1) z = z :=
  joint_detection low (fun i => (h.slot i z).trans ((ho i).ordinary _))
    ((h.compare z).trans (ht _))

theorem smooth_transport (low : ∀ b : Weight I, Lower b D P (p+1))
    (ho : ∀ i, Reachable (φ i)) (ht : Transportable a φ)
    (z : (family a D P).complex.H (p+1)) : h.simplices.chain.map (p+1) z = z :=
  h.smooth_invariance (low a) ho
    (transport h ht (Nat.succ_pos p) (fun b => vanishes_of_simultaneous (low b))) z

end Motion

namespace Passive

variable {u : I → ℝ → Equiv.Perm P} (h : Passive a u)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
theorem reachable (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (i : I) :
    Reachable (h.endpoint D i) := by
  let f : ℝ → Spatial (D × P) := fun t => {
    perm := (Equiv.refl D).prodCongr (u i t)
    smooth := contDiff_fst.prodMk (((h.forward 0 le_rfl).smooth i).comp
      (contDiff_const.prodMk contDiff_snd))
    inverse := contDiff_fst.prodMk (((h.inverse 0 le_rfl).smooth i).comp
      (contDiff_const.prodMk contDiff_snd)) }
  refine ⟨f,?_,?_,?_⟩
  · exact contDiff_snd.fst.prodMk (((h.forward 0 le_rfl).smooth i).comp
      (contDiff_fst.prodMk contDiff_snd.snd))
  · change (Equiv.refl D).prodCongr (u i 0) = 1
    rw [h.start]
    rfl
  · rfl

variable [Nontrivial D]

theorem smooth_invariance (low : ∀ b : Weight I, Lower b D P (p+1))
    (z : (family a D P).complex.H (p+1)) :
    (h.motion D).simplices.chain.map (p+1) z = z :=
  (h.motion D).smooth_transport low (h.reachable D) (h.transportable D) z

theorem smooth_two (z : (family a D P).complex.H 2) :
    (h.motion D).simplices.chain.map 2 z = z :=
  h.smooth_invariance (fun b => below_two b D P) z

end Passive
end HaefligerThurston.ThinArray.Internal
