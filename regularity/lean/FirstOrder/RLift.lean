import FirstOrder.MProject
import FirstOrder.MLower
import FirstOrder.REdge
import FirstOrder.RInterface

/-! Lift one projected edge family per matching and use it at both endpoints. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools
open FiniteOrderTools.Placement.Linear

variable {n p : ℕ} {I T : Type}

private theorem lift_part (x : (slots n I T).Q.cycles p) (U : Set T) :
    ∃ z : (X n (I × ↥U)).complex.cycles p,
      (slots n I ↥U).eval z.val = (fun a : ↥U => x.val a) := by
  have hc : (fun a : ↥U => x.val a) ∈ (slots n I ↥U).Q.cycles p := by
    refine ((slots n I ↥U).Q.cycle p).mpr ⟨?_, ?_⟩
    · apply project_pull (fun a : ↥U => (a : T)) _ p x.val x.property.1
      intro t
      exact (Set.finite_singleton t).preimage Subtype.val_injective.injOn
    · funext a
      exact congrFun (((slots n I T).Q.cycle p).mp x.property).2 a.val
  obtain ⟨z, hz, he⟩ := (slots n I ↥U).lift_cycle p hc
  exact ⟨⟨z, hz⟩, he⟩

private def endpoint (f : T → T) (U : Set T) (hf : Set.InjOn f U) : ↥U ↪ T where
  toFun a := f a
  inj' a b he := Subtype.ext (hf a.property b.property he)

private theorem eval_endpoint (f : T → T) (U : Set T) (hf : Set.InjOn f U)
    (u : (X n (I × ↥U)).complex.cycles p) (x : T → (X n I).A)
    (hu : (slots n I ↥U).eval u.val = (fun a : ↥U => x a)) :
    (slots n I T).eval ((put n I (endpoint f U hf)).linear u.val) =
      Function.extend (fun a : ↥U => f a) (fun a => x a) 0 := by
  let φ := endpoint f U hf
  change _ = Function.extend φ (fun a => x a) 0
  funext t
  by_cases ht : t ∈ Set.range φ
  · obtain ⟨a, rfl⟩ := ht
    rw [φ.injective.extend_apply]
    exact (eval_put φ u.val a).trans (congrFun hu a)
  · rw [Function.extend_apply' _ _ _ ht, Pi.zero_apply]
    exact eval_put_outside φ u.property.1 ht

/-- Lift the edge matchings once, use each lift at both endpoints, then
detect the resulting boundary by the projection to slots. -/
theorem r_lift [Countable I] (low : Lower n p) (hp : 0 < p)
    (z : (X n I).complex.cycles p) (D : Horizontal Key) {y : Fam (X n I).A}
    (hdeg : D.deg = Key.deg) (hrow : D.row = row y)
    (x : (slots n I Key).Q.cycles p) (v : Key → (X n I).A)
    (hv : v ∈ (slots n I Key).Q.chain (p+1))
    (he : (slots n I Key).eval ((root n I origin).linear z.val) =
      (slots n I Key).Q.d v + D.gather (Assembly.clip {e | D.deg e = 1} x.val)) :
    Nonempty (Relation n p I z) := by
  obtain ⟨k, U, hU, split⟩ := r_split D hdeg hrow x.val
  choose u hu using (fun i => lift_part x (U i))
  let S := fun i => endpoint src (U i) (hU i).1
  let T' := fun i => endpoint dst (U i) (hU i).2
  let F (i : Fin k) := (put n I (T' i)).linear (u i).val -
    (put n I (S i)).linear (u i).val
  have hF (i : Fin k) : F i ∈ (X n (I × Key)).complex.cycles p :=
    AddSubgroup.sub_mem _ ((put n I (T' i)).chain.onCycles p (u i).property)
      ((put n I (S i)).chain.onCycles p (u i).property)
  refine ⟨{
    T := Key
    o := origin
    k := k
    D := fun i => ↥(U i)
    s := S
    t := T'
    u := u
    fill := ?_ }⟩
  apply slots_boundary low hp
  · exact AddSubgroup.sub_mem _ ((root n I origin).chain.onCycles p z.property)
      (AddSubgroup.sum_mem _ (fun i _ => hF i))
  · refine ⟨v, hv, ?_⟩
    change (slots n I Key).Q.d v =
      (slots n I Key).eval ((root n I origin).linear z.val - ∑ i, F i)
    rw [map_sub, map_sum, he, split]
    have hslot (i : Fin k) : (slots n I Key).eval (F i) =
        Function.extend (fun a : ↥(U i) => dst a) (fun a => x.val a) 0 -
        Function.extend (fun a : ↥(U i) => src a) (fun a => x.val a) 0 := by
      unfold F
      rw [map_sub]
      exact congrArg₂ (· - ·) (eval_endpoint dst _ (hU i).2 _ x.val (hu i))
        (eval_endpoint src _ (hU i).1 _ x.val (hu i))
    simp_rw [hslot]
    rw [add_sub_cancel_right]

end HTFirst.R
