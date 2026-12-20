import Range.RCarrier
import Range.PDouble

/-! Alternating transport of operators along the faces of a carrier. -/
noncomputable section
namespace HTRange.R.Carrier

open FiniteOrderTools.Placement.Linear

variable {W : ℕ → Type} {p k m n : ℕ} (C : Carrier W p)

/-- A family of operators in a single horizontal degree. -/
abbrev Ops (k : ℕ) := ∀ w : W k, (C.D w).A →+ (C.L w).A

/-- Send an input to each child, evaluate there and return to the parent. -/
def delta : C.Ops k →+ C.Ops (k+1) where
  toFun U w :=
    { toFun := fun x => ∑ j : Fin (k+2), (-1 : ℤ)^j.val •
        (C.G w j).linear (U (C.face w j) ((C.F w j).linear x))
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [map_add, smul_add, Finset.sum_add_distrib] }
  map_zero' := by
    funext w
    apply AddMonoidHom.ext
    intro x
    simp
  map_add' := by
    intro U V
    funext w
    apply AddMonoidHom.ext
    intro x
    simp only [AddMonoidHom.add_apply, Pi.add_apply, map_add,
      smul_add, Finset.sum_add_distrib]
    rfl

theorem delta_apply (U : C.Ops k) (w : W (k+1)) (x : (C.D w).A) :
    C.delta U w x = ∑ j : Fin (k+2), (-1 : ℤ)^j.val •
      (C.G w j).linear (U (C.face w j) ((C.F w j).linear x)) := rfl

theorem delta_post (U : C.Ops k) (w : W (k+1)) (x : (C.D w).A) :
    C.delta (fun v => (C.L v).d.comp (U v)) w x = (C.L w).d (C.delta U w x) := by
  simp only [delta_apply, AddMonoidHom.comp_apply, map_sum, map_zsmul, Model.Map.commute]

theorem delta_pre (U : C.Ops k) (w : W (k+1)) (x : (C.D w).A) :
    C.delta (fun v => (U v).comp (C.D v).d) w x = C.delta U w ((C.D w).d x) := by
  simp only [delta_apply, AddMonoidHom.comp_apply, Model.Map.commute]

theorem delta_grade {U : C.Ops k}
    (hU : ∀ v : W k, ∀ {x}, x ∈ (C.D v).grade m → U v x ∈ (C.L v).grade n)
    (w : W (k+1)) {x} (hx : x ∈ (C.D w).grade m) :
    C.delta U w x ∈ (C.L w).grade n := by
  rw [delta_apply]
  exact AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _
    ((C.G w j).grade (hU _ ((C.F w j).grade hx))) _)

theorem delta_sq (U : C.Ops k) : C.delta (C.delta U) = 0 := by
  funext w
  apply AddMonoidHom.ext
  intro x
  simp only [delta_apply, map_sum, map_zsmul, Pi.zero_apply, AddMonoidHom.zero_apply]
  apply HTRange.double_face_sum
  intro i j h
  have hs : j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
    funext a
    simpa only [Function.comp_apply, Fin.succAbove_succ_of_le j i h,
      Fin.predAbove_succ_of_le i j h] using
      (Fin.succAbove_succAbove_succAbove_predAbove j.succ i a).symm
  exact C.diamond w j.succ i.castSucc i j hs U x

/-- At a singleton there is no nonempty face to read. -/
def bound : (∀ l, C.Ops l) →+ (∀ l, C.Ops l) where
  toFun U
    | 0 => 0
    | l+1 => C.delta (U l)
  map_zero' := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact map_zero (C.delta (k := l))
  map_add' := by
    intro U V
    funext l
    cases l with
    | zero => exact (zero_add _).symm
    | succ l => exact map_add C.delta (U l) (V l)

@[simp] theorem bound_zero (U : ∀ l, C.Ops l) : C.bound U 0 = 0 := rfl

theorem bound_succ (U : ∀ l, C.Ops l) (k : ℕ) :
    C.bound U (k+1) = C.delta (U k) := rfl

theorem bound_sq (U : ∀ l, C.Ops l) : C.bound (C.bound U) = 0 := by
  funext k
  match k with
  | 0 => rfl
  | 1 => exact map_zero (C.delta (k := 0))
  | k+2 => exact C.delta_sq (U k)

theorem bound_congr {U V : ∀ l, C.Ops l} (k : ℕ)
    (h : ∀ l, l < k → U l = V l) : C.bound U k = C.bound V k := by
  cases k with
  | zero => rfl
  | succ k => rw [bound_succ, bound_succ, h k (Nat.lt_succ_self k)]

theorem delta_mask {U : C.Ops k}
    (hg : ∀ v : W k, ∀ {x}, x ∈ (C.D v).grade m → U v x ∈ (C.L v).grade n)
    (hm : ∀ v : W k, ∀ (S : Set (C.A v)) {x}, x ∈ (C.D v).grade m →
      ((C.Q v).keep S).linear (U v x) = U v (((C.P v).keep S).linear x))
    (w : W (k+1)) (S : Set (C.A w)) {x} (hx : x ∈ (C.D w).grade m) :
    ((C.Q w).keep S).linear (C.delta U w x) =
      C.delta U w (((C.P w).keep S).linear x) := by
  rw [delta_apply, delta_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (C.F w i).grade hx
  rw [map_zsmul, C.G_keep w i S (hg _ h), hm _ _ h, C.F_keep w i S hx]

theorem delta_mixed {U : C.Ops k}
    (hU : ∀ v : W k, ∀ {x}, x ∈ (C.D v).grade m → (C.P v).Mixed x → U v x = 0)
    (w : W (k+1)) {x} (hx : x ∈ (C.D w).grade m) (hm : (C.P w).Mixed x) :
    C.delta U w x = 0 := by
  rw [delta_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hU _ ((C.F w i).grade hx) (C.F_mixed w i hx hm), map_zero, smul_zero]

end HTRange.R.Carrier
