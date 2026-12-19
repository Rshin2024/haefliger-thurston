import FiniteSlotModel

/-!
# Local comparison of inverse plots by constant left translation

At two fixed spatial centers read the inverse plots on the same
small increment. The two charts agree up to a single left factor
near each parameter point. This passes to parameter graphs directly.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Filter Topology
open AffinePlot (Point Param last bary)

variable {T S E : Type} [TopologicalSpace T] [TopologicalSpace S]
  [NormedAddCommGroup E] {f g h : T → Equiv.Perm E} {x y z : E}

def Align (f g : T → Equiv.Perm E) (x y : E) : Prop :=
  ∀ t : T, ∃ A : Equiv.Perm E, ∀ᶠ q : T × E in 𝓝 (t,0),
    (f q.1).symm (x+q.2) = A ((g q.1).symm (y+q.2))

namespace Align

theorem refl (f : T → Equiv.Perm E) (x : E) : Align f f x x :=
  fun _ => ⟨1,Eventually.of_forall (fun _ => rfl)⟩

theorem symm (e : Align f g x y) : Align g f y x := by
  intro t
  obtain ⟨A,hA⟩ := e t
  exact ⟨A.symm,hA.mono fun _ h => A.eq_symm_apply.mpr h.symm⟩

theorem trans (e : Align f g x y) (k : Align g h y z) : Align f h x z := by
  intro t
  obtain ⟨A,hA⟩ := e t
  obtain ⟨B,hB⟩ := k t
  refine ⟨A*B,?_⟩
  filter_upwards [hA,hB] with q ha hb
  rw [ha,hb]
  rfl

lemma shift (e : Align f g x y) (u v : Equiv.Perm E) :
    Align (fun t => f t*u) (fun t => g t*v) x y := by
  intro t
  obtain ⟨A,hA⟩ := e t
  refine ⟨u⁻¹*A*v,?_⟩
  filter_upwards [hA] with q hq
  change u.symm ((f q.1).symm _) = u.symm (A (v (v.symm ((g q.1).symm _))))
  rw [hq,Equiv.apply_symm_apply]

lemma pull (e : Align f g x y) {r : S → T} (hr : Continuous r) :
    Align (f ∘ r) (g ∘ r) x y := by
  intro s
  obtain ⟨A,hA⟩ := e (r s)
  have ht : Tendsto (fun q : S × E => (r q.1,q.2)) (𝓝 (s,0)) (𝓝 (r s,0)) :=
    ((hr.comp continuous_fst).prodMk continuous_snd).continuousAt
  refine ⟨A,?_⟩
  filter_upwards [ht.eventually hA] with q hq
  exact hq

lemma graph (e : Align f g x y) {u v : S → Equiv.Perm E} {P Q : S → E → T}
    (hu : ∀ t z, (u t).symm z = (f (P t z)).symm z)
    (hv : ∀ t z, (v t).symm z = (g (Q t z)).symm z)
    (hc : Continuous (Function.uncurry P))
    (he : ∀ s, ∀ᶠ q : S × E in 𝓝 (s,0), P q.1 (x+q.2) = Q q.1 (y+q.2)) :
    Align u v x y := by
  intro s
  obtain ⟨A,hA⟩ := e (P s x)
  have ht : Tendsto (fun q : S × E => (P q.1 (x+q.2),q.2))
      (𝓝 (s,0)) (𝓝 (P s x,0)) := by
    have h : Continuous (fun q : S × E => (P q.1 (x+q.2),q.2)) :=
      (hc.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).prodMk continuous_snd
    simpa only [add_zero] using
      (h.continuousAt (x:=(s,0))).tendsto
  refine ⟨A,?_⟩
  filter_upwards [ht.eventually hA,he s] with q hq hr
  rw [hu,hv,← hr]
  exact hq

end Align
end HaefligerThurston.FiniteSlot
