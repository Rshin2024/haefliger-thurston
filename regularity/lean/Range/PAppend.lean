import Range.PChain

/-! Adjoining a strict final arrow to a walk from a fixed source. -/
noncomputable section
namespace HTRange.Walk
variable {p B h : ℕ} {s : Shape p B}

private structure SnocData (α : Walk s h) {u : Shape p B} (f : Arrow α.last u) where
  w : Walk s (h+1)
  obj_cast : ∀ i : Fin (h+1), w.obj i.castSucc = α.obj i
  last : w.last = u
  via_cast : ∀ i : Fin (h+1), HEq (w.via i.castSucc) (α.via i)
  via_last : HEq (w.via (Fin.last (h+1))) ((α.via (Fin.last h)).trans f)
  arr_cast : ∀ i j : Fin (h+1), ∀ e : i ≤ j,
    HEq (w.arrow i.castSucc j.castSucc e) (α.arrow i j e)
  arr_last : ∀ i : Fin (h+1),
    HEq (w.arrow i.castSucc (Fin.last (h+1)) (Fin.le_last _))
      ((α.arrow i (Fin.last h) (Fin.le_last _)).trans f)

variable (α : Walk s h) {u : Shape p B} (f : Arrow α.last u)

private def snocData (hf : u.dim < α.last.dim) : SnocData α f := by
  let V := Σ t : Shape p B, Arrow s t
  let old (i : Fin (h+1)) : V := ⟨α.obj i, α.via i⟩
  let tip : V := ⟨u, (α.via (Fin.last h)).trans f⟩
  let v (i : Fin (h+2)) : V := Fin.lastCases (motive := fun _ => V) tip old i
  have vc (i : Fin (h+1)) : v i.castSucc = old i := Fin.lastCases_castSucc _
  have vl : v (Fin.last (h+1)) = tip := Fin.lastCases_last
  let edge (x y : V) := ∃ a : Arrow x.1 y.1, x.2.trans a = y.2
  have terminal (i : Fin (h+1)) :
      (α.via i).trans ((α.arrow i (Fin.last h) (Fin.le_last _)).trans f) = tip.2 := by
    rw [← Arrow.trans_assoc, α.commute]
  have edges (i j : Fin (h+2)) (e : i ≤ j) : edge (v i) (v j) := by
    cases i using Fin.lastCases with
    | last =>
      have hj := le_antisymm (Fin.le_last j) e
      subst j
      exact ⟨Arrow.id _, Arrow.trans_id _⟩
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [vc, vl]
        exact ⟨(α.arrow i (Fin.last h) (Fin.le_last _)).trans f, terminal i⟩
      | cast j =>
        rw [vc, vc]
        exact ⟨α.arrow i j e, α.commute i j e⟩
  let a (i j : Fin (h+2)) (e : i ≤ j) := (edges i j e).choose
  have com (i j : Fin (h+2)) (e : i ≤ j) :
      (v i).2.trans (a i j e) = (v j).2 := (edges i j e).choose_spec
  have cancel {x y : Shape p B} (g : Arrow s x) {b c : Arrow x y}
      (eq : g.trans b = g.trans c) : b = c := by
    apply Arrow.ext
    apply DFunLike.coe_injective
    funext i
    exact g.pos.injective (congrArg (fun r => r.pos i) eq)
  have strict (i j : Fin (h+2)) (e : i < j) : (v j).1.dim < (v i).1.dim := by
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) e).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [vc, vl]
        exact hf.trans_le (α.arrow i (Fin.last h) (Fin.le_last _)).dim_le
      | cast j =>
        rw [vc, vc]
        exact α.strict i j e
  let w : Walk s (h+1) :=
    { obj := fun i => (v i).1
      arrow := a
      refl := fun i => cancel (v i).2 ((com i i le_rfl).trans (Arrow.trans_id _).symm)
      comp := by
        intro i j k e g
        apply cancel (v i).2
        rw [← Arrow.trans_assoc, com i j e, com j k g, com i k (e.trans g)]
      strict := strict
      via := fun i => (v i).2
      commute := com }
  have via_eq {x y : V} (eq : x = y) : HEq x.2 y.2 := by cases eq; rfl
  have arrow_eq {i j : Fin (h+2)} (e : i ≤ j) {x y : V}
      (ei : v i = x) (ej : v j = y) (z : Arrow x.1 y.1)
      (ez : x.2.trans z = y.2) : HEq (a i j e) z := by
    subst x
    subst y
    exact heq_of_eq (cancel _ ((com i j e).trans ez.symm))
  exact ⟨w, fun i => congrArg Sigma.fst (vc i), congrArg Sigma.fst vl,
    fun i => via_eq (vc i), via_eq vl,
    fun i j e => arrow_eq e (vc i) (vc j) _ (α.commute i j e),
    fun i => arrow_eq (Fin.le_last _) (vc i) vl _ (terminal i)⟩

def snoc (hf : u.dim < α.last.dim) : Walk s (h+1) := (snocData α f hf).w

variable (hf : u.dim < α.last.dim)

@[simp] theorem snoc_obj_castSucc (i : Fin (h+1)) :
    (α.snoc f hf).obj i.castSucc = α.obj i :=
  (snocData α f hf).obj_cast i

@[simp] theorem snoc_last : (α.snoc f hf).last = u :=
  (snocData α f hf).last

@[simp] theorem snoc_via_castSucc (i : Fin (h+1)) :
    HEq ((α.snoc f hf).via i.castSucc) (α.via i) :=
  (snocData α f hf).via_cast i

@[simp] theorem snoc_via_last :
    HEq ((α.snoc f hf).via (Fin.last (h+1))) ((α.via (Fin.last h)).trans f) :=
  (snocData α f hf).via_last

@[simp] theorem snoc_arrow_castSucc (i j : Fin (h+1)) (e : i ≤ j) :
    HEq ((α.snoc f hf).arrow i.castSucc j.castSucc e) (α.arrow i j e) :=
  (snocData α f hf).arr_cast i j e

@[simp] theorem snoc_arrow_last (i : Fin (h+1)) :
    HEq ((α.snoc f hf).arrow i.castSucc (Fin.last (h+1)) (Fin.le_last _))
      ((α.arrow i (Fin.last h) (Fin.le_last _)).trans f) :=
  (snocData α f hf).arr_last i

end HTRange.Walk
