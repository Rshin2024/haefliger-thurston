import ReceiptTop

/-! An identity extension and a subfamily restriction have the same
effect on estimates. The indexing datum records the common properties. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Slit
open scoped Classical ContDiff RealInnerProductSpace
open AffinePlot (Point last)
open Placement.Linear (Relabel)
variable {I J K E F : Type} {a : Weight I} {b : Weight J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

structure Reindex (a : Weight I) (b : Weight J) where
  idx : J → Option I
  transfer : ∀ {P : I → Prop}, (∀ᶠ i in cofinite, P i) →
    ∀ᶠ j in cofinite, ∀ i, idx j = some i → P i
  lift : Witness a → Witness b
  same : ∀ (w : Witness a) {j i}, idx j = some i → (lift w).val j = w.val i

namespace Reindex
variable (f : Reindex a b)

def use (x : I → K) (d : K) (j : J) : K := ((f.idx j).map x).getD d

lemma hit {j : J} {i : I} (h : f.idx j = some i) (x : I → K) (d : K) : f.use x d j = x i := by
  rw [use,h];rfl

lemma miss {j : J} (h : f.idx j = none) (x : I → K) (d : K) : f.use x d j = d := by
  rw [use,h];rfl

def act {G : Type} [AddCommGroup G] : (I → G) →+ (J → G) where
  toFun x := f.use x 0
  map_zero' := by
    funext j
    cases e : f.idx j with
    | none => exact f.miss e _ _
    | some _ => exact f.hit e _ _
  map_add' x y := by
    funext j
    rw [Pi.add_apply]
    cases e : f.idx j with
    | none => rw [f.miss e,f.miss e,f.miss e,zero_add]
    | some _ => rw [f.hit e,f.hit e,f.hit e,Pi.add_apply]

def put (r : Relabel a b) : Reindex a b where
  idx := r.put some (fun _ => none)
  transfer := by
    intro P h
    apply r.lift_eventual
    · filter_upwards [h] with i hi
      intro k e
      rw [r.hit] at e
      exact Option.some.inj e ▸ hi
    exact Eventually.of_forall (fun j e i h => by rw [r.miss _ _ e] at h;cases h)
  lift := r.witness
  same := by
    intro w j i e
    by_cases h : j ∈ range r.slot
    · obtain ⟨k,rfl⟩ := h
      rw [r.hit] at e
      rw [r.witness_apply,Option.some.inj e]
    rw [r.miss _ _ h] at e
    cases e

lemma put_act {G : Type} [AddCommGroup G] (r : Relabel a b) (x : I → G) :
    (put r).act x = r.zeroExtend x := by
  funext j
  change (put r).use x 0 j = _
  by_cases h : j ∈ range r.slot
  · obtain ⟨k,rfl⟩ := h
    exact ((put r).hit (j:=r.slot k) (i:=k) (r.hit some (fun _ => none) k) _ _).trans (r.zero_hit x k).symm
  exact ((put r).miss (j:=j) (r.miss some (fun _ => none) h) _ _).trans (r.zero_miss x h).symm

def take (a : Weight I) (t : J → I) (h : Tendsto t cofinite cofinite) :
    Reindex a (a.pull t h) where
  idx j := some (t j)
  transfer hp := (h.eventually hp).mono (fun _ e _ k => Option.some.inj k ▸ e)
  lift w := w.pull t h
  same w _ _ e := congrArg w.val (Option.some.inj e)

end Reindex
end HaefligerThurston.Receipt
