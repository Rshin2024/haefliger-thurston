import FirstOrder.SAdd
import FirstOrder.SEnds
import FirstOrder.SMoves
import FirstOrder.SArrange
import FirstOrder.SAlign
import FirstOrder.CCompareData

/-! # Geometric evaluation of endpoint differences

One saved diagonal primitive suffices to compare repeated copies over any
finite paths at each slot. The paths need no common length bound. Every
comparison uses a finite sum of equalities in the quotient by boundaries. -/

noncomputable section
namespace HTFirst.S
open FiniteOrderTools.Assembly

variable {n p : ℕ} {I T D : Type} {Q : I × D → ℝ}

theorem Track.constant (t : Track n I D Q) (X0 : Input n p I D Q)
    {K : Type} [Fintype K] (color : (I × D) × ℕ → K) (act : K → Local.Actor n I)
    (hm : Moves t color act) : X0.value t.first = X0.value t.last := by
  let m : AdditiveFamily ((I × D) × ℕ) (Val n p I) :=
    ⟨t.value X0, t.empty X0, t.add X0⟩
  have h := Route.telescope m t.len color (t.move_value X0 color act hm)
  exact (t.first_value X0).symm.trans (h.trans (t.last_value X0))

theorem Link.equal {u v : Site n I D} (path : Link Q u v) (X0 : Input n p I D Q) :
    X0.value u = X0.value v := by
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | track t color act hm => exact t.constant X0 color act hm
  | direct hu hv B hm => exact X0.direct hu hv B hm

/-- A single initial placement works for every finite system of comparisons
whose chosen cycles and diagonal primitives fit the endpoint budgets. -/
theorem comparison {n p : ℕ} [NeZero n] {I T : Type} [Countable I] [Countable T] :
    Comparison n p I T := by
  intro P hP
  obtain ⟨δ, hd, ⟨C⟩⟩ := clock_exists n I
  obtain ⟨q, hq⟩ := addresses T
  obtain ⟨μ, ⟨R⟩⟩ := arrange C hd hP q hq
  let u := located C.e C.step (fun i => (q i : ℝ)) μ
  let L := R.safe.place hP
  have ha : ∀ i t, L.active i t := fun _ _ => trivial
  refine ⟨L, rfl, ha, ?_⟩
  intro D _ s t Q hQ hs ht z hz hfit W hW hWfit hdiag
  let X0 : Input n p I D Q := ⟨hQ,z,hz,hfit,W,hW,hWfit,hdiag⟩
  have h := link_along C q hq μ R s t hQ hs ht
  apply (val_eq _ _).mp
  exact (X0.align L t ha ht (u.along t) (R.along t ht).safe (fun _ => rfl)
    (fun _ => rfl)).symm.trans ((h.equal X0).symm.trans
      (X0.align L s ha hs (u.along s) (R.along s hs).safe (fun _ => rfl) (fun _ => rfl)))

end HTFirst.S

