import Audit.EtaleCore

/-!
# Consecutive arrows in the germ groupoid

A string has k arrows and k+1 vertices. The topology is the subspace
topology of the ordinary finite product.
-/

noncomputable section
namespace RegularityProfile.Audit

variable [Regularity] {n k : ℕ}

/-- Keep every vertex, including the sole vertex of an empty string. -/
abbrev GermString (n k : ℕ) :=
  {p : (V k → E n) × (Fin k → Arrow n) //
    ∀ i, source (p.2 i) = p.1 i.castSucc ∧ target (p.2 i) = p.1 i.succ}

def adjacent (p : GermNerve n k) : GermString n k :=
  ⟨(p.val.1, fun i => p.val.2 i.castSucc i.succ),
    fun i => p.property.1 i.castSucc i.succ⟩

theorem continuous_adjacent : Continuous (adjacent (n:=n) (k:=k)) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.fst.prodMk (continuous_pi fun i =>
    (continuous_apply i.succ).comp ((continuous_apply i.castSucc).comp
      continuous_subtype_val.snd))

/-- Empty strings are objects. -/
def emptyStringHomeo (n : ℕ) : GermString n 0 ≃ₜ E n where
  toFun p := p.val.1 0
  invFun x := ⟨(fun _ => x, Fin.elim0), fun i => Fin.elim0 i⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun i => Fin.elim0 i)
    funext i
    exact congrArg p.val.1 (show (0 : V 0) = i from Fin.ext (by omega))
  right_inv _ := rfl
  continuous_toFun := (continuous_apply _).comp continuous_subtype_val.fst
  continuous_invFun := ((continuous_pi fun _ => continuous_id).prodMk
    continuous_const).subtype_mk _

/-- The subspace of the product of k+1 copies of the arrow space
in which consecutive arrows are composable. -/
abbrev ComposableGerms (n : ℕ) (k : ℕ) :=
  {a : Fin (k+1) → Arrow n // ∀ i : Fin k, target (a i.castSucc) = source (a i.succ)}

def forgetObjects (x : GermString n (k+1)) : ComposableGerms n k :=
  ⟨x.val.2,fun i => (x.property i.castSucc).2.trans (x.property i.succ).1.symm⟩

def ends (a : ComposableGerms n k) : V (k+1) → E n :=
  Fin.cons (α:=fun _ => E n) (source (a.val 0)) (fun i => target (a.val i))

lemma ends_zero (a : ComposableGerms n k) : ends a 0 = source (a.val 0) := Fin.cons_zero _ _

lemma ends_succ (a : ComposableGerms n k) (i : Fin (k+1)) :
    ends a i.succ = target (a.val i) := Fin.cons_succ _ _ _

lemma ends_cast (a : ComposableGerms n k) (i : Fin (k+1)) :
    ends a i.castSucc = source (a.val i) := by
  cases i using Fin.cases with
  | zero => exact ends_zero _
  | succ j => exact (ends_succ a j.castSucc).trans (a.property _)

def withVertices (a : ComposableGerms n k) : GermString n (k+1) :=
  ⟨(ends a,a.val),fun i => ⟨(ends_cast a i).symm,(ends_succ a i).symm⟩⟩

lemma vertices_forgetObjects (x : GermString n (k+1)) : withVertices (forgetObjects x) = x := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  cases i using Fin.cases with
  | zero => exact (ends_zero (forgetObjects x)).trans (x.property 0).1
  | succ j => exact (ends_succ (forgetObjects x) j).trans (x.property j).2

lemma continuous_ends (k : ℕ) : Continuous (ends (n:=n) (k:=k)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [ends_zero]
    exact continuous_source.comp ((continuous_apply _).comp continuous_subtype_val)
  | succ j =>
    simp only [ends_succ]
    exact continuous_target.comp ((continuous_apply _).comp continuous_subtype_val)

def forgetObjectsHomeo (n : ℕ) (k : ℕ) :
    GermString n (k+1) ≃ₜ ComposableGerms n k where
  toFun := forgetObjects
  invFun := withVertices
  left_inv := vertices_forgetObjects
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := ((continuous_ends k).prodMk continuous_subtype_val).subtype_mk _

def singletonHomeo (n : ℕ) :
    ComposableGerms n 0 ≃ₜ Arrow n where
  toFun a := a.val 0
  invFun a := ⟨fun _ => a,fun i => Fin.elim0 i⟩
  left_inv a := Subtype.ext (funext fun i =>
    congrArg a.val (show (0 : Fin (0+1)) = i from Fin.ext (by omega)))
  right_inv _ := rfl
  continuous_toFun := (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := (continuous_pi fun _ => continuous_id).subtype_mk _

end RegularityProfile.Audit
