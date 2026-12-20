import Range.MModel

/-! # Erasing whole blocks and projecting to chains killed by the erasers -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools.Placement.Linear
open scoped Classical

variable {n r k m : ℕ} {M : Marks} {U : Set (E n)}

namespace YObj

/-- Reset every entry in one block to the base plot. -/
def erased (x : YObj n r M U k) (i : M.B) : YObj n r M U k := by
  let v := fun (j : M.B) (l : Fin (M.len j)) => if j = i then x.base else x.entry j l
  have sub (j : M.B) : moved x.base (v j) ⊆ x.active j := by
    rintro a ⟨l,s,h⟩
    by_cases e : j = i
    · exact False.elim (h (by simp [v,e]))
    exact ⟨l,s,by simpa only [v,ite_eq_right e] using h⟩
  exact ⟨x.base,v,fun j t h => (x.disjoint h).mono (sub j) (sub t)⟩

@[simp] theorem erased_base (x : YObj n r M U k) (i : M.B) :
    (x.erased i).base = x.base := rfl

theorem erased_entry (x : YObj n r M U k) (i j : M.B) (l : Fin (M.len j)) :
    (x.erased i).entry j l = if j = i then x.base else x.entry j l := rfl

@[simp] theorem erased_self (x : YObj n r M U k) (i : M.B) (l : Fin (M.len i)) :
    (x.erased i).entry i l = x.base := ite_eq_left rfl

theorem erased_other (x : YObj n r M U k) {i j : M.B} (h : j ≠ i)
    (l : Fin (M.len j)) : (x.erased i).entry j l = x.entry j l := ite_eq_right h

theorem erased_active (x : YObj n r M U k) (i : M.B) :
    (x.erased i).active i = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro a ⟨l,s,h⟩
  exact h (by rw [erased_self, erased_base])

theorem erased_sub (x : YObj n r M U k) (i : M.B) :
    (x.erased i).allActive ⊆ x.allActive := by
  rintro a ⟨j,h⟩
  by_cases e : j = i
  · subst j
    rw [erased_active] at h
    exact h.elim
  refine ⟨j,?_⟩
  obtain ⟨l,s,hs⟩ := h
  exact ⟨l,s,by simpa only [erased_other _ e, erased_base] using hs⟩

theorem Same.erased {x y : YObj n r M U k} (h : x.Same y) (i : M.B) :
    (x.erased i).Same (y.erased i) := by
  refine ⟨?_, fun s => (h.2 s).mono (x.erased_sub i)⟩
  intro j l s
  by_cases e : j = i
  · subst j
    simp [w]
  · simpa only [w, erased_other _ e, erased_base] using h.1 j l s

theorem erased_comm (x : YObj n r M U k) (i j : M.B) :
    (x.erased i).erased j = (x.erased j).erased i := by
  refine YObj.ext ?_ ?_
  · rfl
  intro a l
  simp only [erased_entry, erased_base]
  split <;> split <;> rfl

theorem erased_inactive {x : YObj n r M U k} {i : M.B} (h : x.active i = ∅) :
    x.erased i = x := by
  refine YObj.ext ?_ ?_
  · rfl
  intro j l
  by_cases e : j = i
  · subst j
    rw [erased_self]
    apply Subtype.ext
    apply Critical.Component.Plot.ext
    intro s
    apply Equiv.ext
    intro a
    by_contra hv
    have h' : a ∈ x.active i := ⟨l,s,Ne.symm hv⟩
    rw [h] at h'
    exact h'
  exact x.erased_other e l

@[simp] theorem erased_idem (x : YObj n r M U k) (i : M.B) :
    (x.erased i).erased i = x.erased i := erased_inactive (x.erased_active i)

end YObj

def allMarks (M : Marks) : List M.B := Finset.univ.toList

theorem mem_allMarks (M : Marks) (i : M.B) : i ∈ allMarks M := by
  simp [allMarks]

private def foldErase {I A : Type} [AddCommGroup A] (e : I → A →+ A) :
    List I → A →+ A
  | [] => AddMonoidHom.id _
  | i :: l => (AddMonoidHom.id _ - e i).comp (foldErase e l)

private lemma foldErase_map {I A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : I → A →+ A) (e' : I → B →+ B) (f : A →+ B)
    (h : ∀ i z, f (e i z) = e' i (f z)) (L : List I) (z : A) :
    f (foldErase e L z) = foldErase e' L (f z) := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    change f (foldErase e l z - e i (foldErase e l z)) =
      foldErase e' l (f z) - e' i (foldErase e' l (f z))
    rw [map_sub,h,ih]

private lemma foldErase_grade {I : Type} {L : Model} (e : I → Model.Map L L)
    (l : List I) {z : L.A} (hz : z ∈ L.grade k) :
    foldErase (fun i => (e i).linear) l z ∈ L.grade k := by
  induction l with
  | nil => exact hz
  | cons i l h => exact (L.grade k).sub_mem h ((e i).grade h)

private lemma foldErase_zero {I A : Type} [AddCommGroup A] (e : I → A →+ A)
    (comm : ∀ i j z, e i (e j z) = e j (e i z))
    (idem : ∀ i z, e i (e i z) = e i z)
    {i : I} {l : List I} (hi : i ∈ l) (z : A) : e i (foldErase e l z) = 0 := by
  induction l with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j l ih =>
    change e i (foldErase e l z - e j (foldErase e l z)) = 0
    rw [map_sub]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [idem, sub_self]
    · rw [comm, ih h, map_zero, sub_zero]

private lemma foldErase_fix {I A : Type} [AddCommGroup A] (e : I → A →+ A)
    (l : List I) {z : A} (hz : ∀ i, e i z = 0) : foldErase e l z = z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change foldErase e l z - e i (foldErase e l z) = z
    rw [ih, hz, sub_zero]

private lemma maps_commute {L K : Model} (f : Model.Map L K)
    (a : Model.Map L L) (b : Model.Map K K)
    (h : ∀ j (x : L.obj j), f.f (a.f x) = b.f (f.f x)) (z : L.A) :
    f.linear (a.linear z) = b.linear (f.linear z) := by
  apply Model.on_gen (f := f.linear.comp a.linear) (g := b.linear.comp f.linear)
  intro j x
  simp only [AddMonoidHom.comp_apply, Model.Map.linear_gen, h]

private lemma maps_idem {L : Model} (f : Model.Map L L)
    (h : ∀ j (x : L.obj j), f.f (f.f x) = f.f x) (z : L.A) :
    f.linear (f.linear z) = f.linear z := by
  apply Model.on_gen (f := f.linear.comp f.linear) (g := f.linear)
  intro j x
  simp only [AddMonoidHom.comp_apply, Model.Map.linear_gen, h]

theorem YObj.erased_basepoint (n r : ℕ) (M : Marks) (U : Set (E n)) (k : ℕ) (i : M.B) :
    (yBase n r M U k).erased i = yBase n r M U k := by
  apply YObj.ext
  · rfl
  intro j l
  rw [YObj.erased_entry]
  split <;> rfl

theorem YObj.erased_pull (x : YObj n r M U k) (i : M.B)
    (u : Fin (m+1) → Fin (k+1)) :
    (x.pull u).erased i = (x.erased i).pull u := by
  apply YObj.ext
  · rfl
  intro j l
  rw [YObj.erased_entry]
  change (if j = i then x.base.pull u else (x.entry j l).pull u) =
    ((x.erased i).entry j l).pull u
  rw [YObj.erased_entry]
  split <;> rfl

def erase (n r : ℕ) (M : Marks) (U : Set (E n)) (i : M.B) :
    Model.Map (Y n r M U) (Y n r M U) where
  f x := YObj.erased x i
  based k := YObj.erased_basepoint n r M U k i
  pull x u := YObj.erased_pull x i u

theorem erase_apply (i : M.B) (x : YObj n r M U k) :
    (erase n r M U i).f x = x.erased i := rfl

theorem erase_inactive {x : YObj n r M U k} {i : M.B} (h : x.active i = ∅) :
    (erase n r M U i).f x = x := x.erased_inactive h

theorem erase_comm (i j : M.B) (z : (Y n r M U).A) :
    (erase n r M U i).linear ((erase n r M U j).linear z) =
      (erase n r M U j).linear ((erase n r M U i).linear z) :=
  maps_commute _ _ _ (fun _ x => YObj.erased_comm x j i) z

theorem erase_idem (i : M.B) (z : (Y n r M U).A) :
    (erase n r M U i).linear ((erase n r M U i).linear z) = (erase n r M U i).linear z :=
  maps_idem _ (fun _ x => YObj.erased_idem x i) z

/-- Active chains have zero image under every erasure. -/
def Active (z : (Y n r M U).A) : Prop :=
  ∀ i, (erase n r M U i).linear z = 0

/-- Successively remove the chains already independent of each listed block. -/
def P (n r : ℕ) (M : Marks) (U : Set (E n)) (L : List M.B) :
    (Y n r M U).A →+ (Y n r M U).A :=
  foldErase (fun i => (erase n r M U i).linear) L

theorem P_nil (z : (Y n r M U).A) : P n r M U [] z = z := rfl

theorem P_cons (i : M.B) (L : List M.B) (z : (Y n r M U).A) :
    P n r M U (i :: L) z =
      P n r M U L z - (erase n r M U i).linear (P n r M U L z) := rfl

theorem P_grade (L : List M.B) {z : (Y n r M U).A} (hz : z ∈ (Y n r M U).grade k) :
    P n r M U L z ∈ (Y n r M U).grade k := foldErase_grade (erase n r M U) L hz

theorem P_d (L : List M.B) (z : (Y n r M U).A) :
    (Y n r M U).d (P n r M U L z) = P n r M U L ((Y n r M U).d z) :=
  foldErase_map _ _ _ (fun i => (erase n r M U i).commute) L z

theorem erase_P (i : M.B) (L : List M.B) (z : (Y n r M U).A) :
    (erase n r M U i).linear (P n r M U L z) =
      P n r M U L ((erase n r M U i).linear z) :=
  foldErase_map _ _ _ (erase_comm i) L z

theorem P_erased {L : List M.B} {i : M.B} (hi : i ∈ L) (z : (Y n r M U).A) :
    (erase n r M U i).linear (P n r M U L z) = 0 :=
  foldErase_zero _ erase_comm erase_idem hi z

theorem P_active (L : List M.B) (hL : ∀ i, i ∈ L) (z : (Y n r M U).A) :
    Active (P n r M U L z) := fun i => P_erased (hL i) z

theorem P_fix (L : List M.B) {z : (Y n r M U).A} (hz : Active z) :
    P n r M U L z = z := foldErase_fix _ L hz

theorem P_kill {L : List M.B} {i : M.B} (hi : i ∈ L) {z : (Y n r M U).A}
    (hz : (erase n r M U i).linear z = z) : P n r M U L z = 0 := by
  have h := P_erased hi z
  rwa [erase_P, hz] at h

theorem P_cycle (L : List M.B) {z : (Y n r M U).A}
    (hz : z ∈ (Y n r M U).complex.cycles k) :
    P n r M U L z ∈ (Y n r M U).complex.cycles k := by
  refine ⟨P_grade L hz.1, ?_⟩
  have hd : (Y n r M U).d z = 0 := hz.2
  change (Y n r M U).d (P n r M U L z) = 0
  rw [P_d, hd, map_zero]

theorem P_bounds (L : List M.B) {z : (Y n r M U).A}
    (hz : z ∈ (Y n r M U).complex.bounds k) :
    P n r M U L z ∈ (Y n r M U).complex.bounds k := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨_,P_grade L hv,P_d L v⟩

theorem P_kill_red {L : List M.B} {i : M.B} (hi : i ∈ L)
    {x : YObj n r M U k} (h : x.active i = ∅) :
    P n r M U L (Model.red (M := Y n r M U) x) = 0 := by
  apply P_kill hi
  exact ((erase n r M U i).linear_red x).trans
    (congrArg (Model.red (M := Y n r M U)) (erase_inactive h))

theorem P_kill_gen {L : List M.B} {i : M.B} (hi : i ∈ L)
    {x : YObj n r M U k} (h : x.active i = ∅) :
    P n r M U L (Model.gen (M := Y n r M U) x) = 0 := by
  apply P_kill hi
  exact ((erase n r M U i).linear_gen x).trans
    (congrArg (Model.gen (M := Y n r M U)) (erase_inactive h))

theorem P_idem (L : List M.B) (z : (Y n r M U).A) :
    P n r M U L (P n r M U L z) = P n r M U L z := by
  have fixed (L' : List M.B) (h : ∀ i ∈ L', i ∈ L) :
      P n r M U L' (P n r M U L z) = P n r M U L z := by
    induction L' with
    | nil => rfl
    | cons i l ih =>
      rw [P_cons, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),
        P_erased (h i List.mem_cons_self), sub_zero]
  exact fixed L (fun _ hi => hi)

theorem Active.sub {z w : (Y n r M U).A} (hz : Active z) (hw : Active w) :
    Active (z - w) := by
  intro i
  rw [map_sub,hz i,hw i,sub_zero]

theorem Active.d {z : (Y n r M U).A} (hz : Active z) :
    Active ((Y n r M U).d z) := by
  intro i
  rw [← Model.Map.commute,hz i,map_zero]

/-- The quotient eraser is defined from the same operation on representatives. -/
def ZObj.erased (x : ZObj n r M U k) (i : M.B) : ZObj n r M U k :=
  Quotient.map (fun y => YObj.erased y i) (fun _ _ h => YObj.Same.erased h i) x

theorem YObj.erased_cls (x : YObj n r M U k) (i : M.B) :
    x.cls.erased i = (x.erased i).cls := rfl

def zErase (n r : ℕ) (M : Marks) (U : Set (E n)) (i : M.B) :
    Model.Map (Z n r M U) (Z n r M U) where
  f x := ZObj.erased x i
  based k := congrArg YObj.cls (YObj.erased_basepoint n r M U k i)
  pull x u := by
    induction x using Quotient.inductionOn with
    | _ y => exact congrArg YObj.cls (YObj.erased_pull y i u)

theorem zErase_apply (i : M.B) (x : YObj n r M U k) :
    (zErase n r M U i).f x.cls = (x.erased i).cls := rfl

theorem zErase_comm (i j : M.B) (z : (Z n r M U).A) :
    (zErase n r M U i).linear ((zErase n r M U j).linear z) =
      (zErase n r M U j).linear ((zErase n r M U i).linear z) := by
  refine maps_commute (zErase n r M U i) (zErase n r M U j) (zErase n r M U j) ?_ z
  intro k x
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls (YObj.erased_comm y j i)

theorem zErase_idem (i : M.B) (z : (Z n r M U).A) :
    (zErase n r M U i).linear ((zErase n r M U i).linear z) = (zErase n r M U i).linear z := by
  refine maps_idem (zErase n r M U i) ?_ z
  intro k x
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls (YObj.erased_idem y i)

theorem q_erase (i : M.B) (z : (Y n r M U).A) :
    (q n r M U).linear ((erase n r M U i).linear z) =
      (zErase n r M U i).linear ((q n r M U).linear z) :=
  maps_commute (q n r M U) (erase n r M U i) (zErase n r M U i)
    (fun _ x => (YObj.erased_cls x i).symm) z

def zP (n r : ℕ) (M : Marks) (U : Set (E n)) (L : List M.B) :
    (Z n r M U).A →+ (Z n r M U).A :=
  foldErase (fun i => (zErase n r M U i).linear) L

theorem zP_nil (z : (Z n r M U).A) : zP n r M U [] z = z := rfl

theorem zP_cons (i : M.B) (L : List M.B) (z : (Z n r M U).A) :
    zP n r M U (i :: L) z =
      zP n r M U L z - (zErase n r M U i).linear (zP n r M U L z) := rfl

theorem zP_grade (L : List M.B) {z : (Z n r M U).A} (hz : z ∈ (Z n r M U).grade k) :
    zP n r M U L z ∈ (Z n r M U).grade k := foldErase_grade (zErase n r M U) L hz

theorem zP_d (L : List M.B) (z : (Z n r M U).A) :
    (Z n r M U).d (zP n r M U L z) = zP n r M U L ((Z n r M U).d z) :=
  foldErase_map _ _ _ (fun i => (zErase n r M U i).commute) L z

theorem q_P (L : List M.B) (z : (Y n r M U).A) :
    (q n r M U).linear (P n r M U L z) = zP n r M U L ((q n r M U).linear z) :=
  foldErase_map (fun i => (erase n r M U i).linear) (fun i => (zErase n r M U i).linear)
    (q n r M U).linear q_erase L z

theorem zP_q_active (L : List M.B) {z : (Y n r M U).A} (hz : Active z) :
    zP n r M U L ((q n r M U).linear z) = (q n r M U).linear z := by
  rw [← q_P, P_fix L hz]

theorem q_P_boundary (L : List M.B) {z b : (Y n r M U).A} (hz : Active z)
    (h : (Z n r M U).d ((q n r M U).linear b) = (q n r M U).linear z) :
    (Z n r M U).d ((q n r M U).linear (P n r M U L b)) = (q n r M U).linear z := by
  rw [q_P, zP_d, h, zP_q_active L hz]

end HTRange
