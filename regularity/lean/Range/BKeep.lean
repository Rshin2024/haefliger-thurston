import Range.BRestrict

/-! Clopen restriction, extension by identity, and their linear identities. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport
open scoped Classical

variable {n r k : ℕ} {M : Marks} {U V W S T : Set (E n)}

private theorem outside (x : XObj n r U k) (s : Δ k) {a : E n} (ha : a ∉ U) :
    x.val.val s a = a := by
  obtain ⟨_, _, sub, supp⟩ := x.property
  exact supp s a fun h => ha (sub h)

private theorem kept_at (x : XObj n r U k) (h : Split U W) (i : W ⊆ V)
    (s : Δ k) (a : E n) :
    ((x.restrict h).incl i).val.val s a = if a ∈ W then x.val.val s a else a := by
  by_cases ha : a ∈ W
  · rw [ite_eq_left ha]
    exact x.restrict_in h s ha
  · rw [ite_eq_right ha]
    exact x.restrict_out h s ha

private theorem x_restrict_incl (h : Split U W) (x : XObj n r W k) :
    (x.incl h.sub).restrict h = x := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ W
  · exact XObj.restrict_in _ h s ha
  · rw [XObj.restrict_out _ h s ha, outside x s ha]

theorem zRestrict_zIncl (h : Split U W) (x : (Z n r M W).obj k) :
    (zRestrict n r M h).f ((zIncl n r M h.sub).f x) = x := by
  induction x using Quotient.inductionOn with
  | _ y =>
    have e : (y.incl h.sub).restrict h = y :=
      YObj.ext (x_restrict_incl h y.base) fun i l => x_restrict_incl h (y.entry i l)
    exact congrArg YObj.cls e

theorem zRestrict_zIncl_linear (h : Split U W) (x : (Z n r M W).A) :
    (zRestrict n r M h).linear ((zIncl n r M h.sub).linear x) = x := by
  apply Model.on_gen (f := (zRestrict n r M h).linear.comp (zIncl n r M h.sub).linear)
    (g := AddMonoidHom.id _)
  intro k a
  rw [AddMonoidHom.comp_apply, Model.Map.linear_gen, Model.Map.linear_gen,
    zRestrict_zIncl]
  rfl

private theorem x_keep_all (h : Split U W) (e : W = U) (x : XObj n r U k) :
    (x.restrict h).incl h.sub = x := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  rw [kept_at]
  by_cases ha : a ∈ W
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha]
    exact (outside x s (e ▸ ha)).symm

theorem zKeep_all (h : Split U W) (e : W = U) (x : (Z n r M U).obj k) :
    (zKeep n r M h).f x = x := by
  induction x using Quotient.inductionOn with
  | _ y =>
    have f : (y.restrict h).incl h.sub = y :=
      YObj.ext (x_keep_all h e y.base) fun i l => x_keep_all h e (y.entry i l)
    exact congrArg YObj.cls f

theorem zKeep_all_linear (h : Split U W) (e : W = U) (x : (Z n r M U).A) :
    (zKeep n r M h).linear x = x := by
  apply Model.on_gen (f := (zKeep n r M h).linear) (g := AddMonoidHom.id _)
  intro k a
  rw [Model.Map.linear_gen, zKeep_all h e]
  rfl

private theorem x_keep_empty (h : Split U W) (e : W = ∅) (x : XObj n r U k) :
    (x.restrict h).incl h.sub = xBase n r U k := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  rw [kept_at, ite_eq_right (show a ∉ W by rw [e]; exact Set.notMem_empty _)]
  rfl

theorem zKeep_empty (h : Split U W) (e : W = ∅) (x : (Z n r M U).obj k) :
    (zKeep n r M h).f x = (Z n r M U).base k := by
  induction x using Quotient.inductionOn with
  | _ y =>
    have f : (y.restrict h).incl h.sub = yBase n r M U k :=
      YObj.ext (x_keep_empty h e y.base) fun i l => x_keep_empty h e (y.entry i l)
    exact congrArg YObj.cls f

/-- The empty restriction kills the reduced grade. -/
theorem zKeep_empty_linear (h : Split U W) (e : W = ∅)
    {x : (Z n r M U).A} (hx : x ∈ (Z n r M U).grade k) :
    (zKeep n r M h).linear x = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply (AddSubgroup.closure_le _).mpr _ hx
  rintro _ ⟨a,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [Model.Map.linear_red, zKeep_empty h e, Model.red_base]

private theorem x_keep_inter (h : Split U W) (g : Split U S) (l : Split U T)
    (e : T = W ∩ S) (x : XObj n r U k) :
    ((((x.restrict g).incl g.sub).restrict h).incl h.sub) =
      (x.restrict l).incl l.sub := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  rw [kept_at, kept_at, kept_at]
  by_cases hw : a ∈ W <;> simp [e, hw]

theorem zKeep_inter (h : Split U W) (g : Split U S) (l : Split U T)
    (e : T = W ∩ S) (x : (Z n r M U).obj k) :
    (zKeep n r M h).f ((zKeep n r M g).f x) = (zKeep n r M l).f x := by
  induction x using Quotient.inductionOn with
  | _ y =>
    have f : (((y.restrict g).incl g.sub).restrict h).incl h.sub =
        (y.restrict l).incl l.sub :=
      YObj.ext (x_keep_inter h g l e y.base)
        fun i j => x_keep_inter h g l e (y.entry i j)
    exact congrArg YObj.cls f

theorem zKeep_inter_linear (h : Split U W) (g : Split U S) (l : Split U T)
    (e : T = W ∩ S) (x : (Z n r M U).A) :
    (zKeep n r M h).linear ((zKeep n r M g).linear x) = (zKeep n r M l).linear x := by
  apply Model.on_gen (f := (zKeep n r M h).linear.comp (zKeep n r M g).linear)
    (g := (zKeep n r M l).linear)
  intro k a
  rw [AddMonoidHom.comp_apply, Model.Map.linear_gen, Model.Map.linear_gen,
    zKeep_inter h g l e, Model.Map.linear_gen]

private theorem x_keep_incl (h : Split U W) (i : S ⊆ U) (l : Split S T)
    (e : T = S ∩ W) (x : XObj n r S k) :
    ((x.incl i).restrict h).incl h.sub = (x.restrict l).incl (l.sub.trans i) := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  rw [kept_at, kept_at]
  change (if a ∈ W then x.val.val s a else a) = _
  by_cases hs : a ∈ S
  · simp [e, hs]
  · simp [outside x s hs, e, hs]

theorem zKeep_incl (h : Split U W) (i : S ⊆ U) (l : Split S T)
    (e : T = S ∩ W) (x : (Z n r M S).obj k) :
    (zKeep n r M h).f ((zIncl n r M i).f x) =
      (zIncl n r M (l.sub.trans i)).f ((zRestrict n r M l).f x) := by
  induction x using Quotient.inductionOn with
  | _ y =>
    have f : ((y.incl i).restrict h).incl h.sub =
        (y.restrict l).incl (l.sub.trans i) :=
      YObj.ext (x_keep_incl h i l e y.base)
        fun j b => x_keep_incl h i l e (y.entry j b)
    exact congrArg YObj.cls f

theorem zKeep_incl_linear (h : Split U W) (i : S ⊆ U) (l : Split S T)
    (e : T = S ∩ W) (x : (Z n r M S).A) :
    (zKeep n r M h).linear ((zIncl n r M i).linear x) =
      (zIncl n r M (l.sub.trans i)).linear ((zRestrict n r M l).linear x) := by
  apply Model.on_gen (f := (zKeep n r M h).linear.comp (zIncl n r M i).linear)
    (g := (zIncl n r M (l.sub.trans i)).linear.comp (zRestrict n r M l).linear)
  intro k a
  simp only [AddMonoidHom.comp_apply, Model.Map.linear_gen, zKeep_incl h i l e]

end HTRange
