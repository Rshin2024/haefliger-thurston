import FiniteDirect.RankOnePath

/-!
# Local representatives for a family of path classes

Choose one path from a fixed point to every value of a map. Locally
these paths need only be homotopic to a continuously varying family.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.RankOne
open scoped Topology unitInterval
open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {o : Y}
    {f g : C(X,Y)}

def Guided (o : Y) (f : C(X,Y)) : Prop :=
  ∃ p : ∀ x, Path o (f x), ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ q : ∀ y : U, Path o (f y.val),
      Continuous (fun z : U × I => q z.1 z.2) ∧ ∀ y, (p y.val).Homotopic (q y)

theorem Guided.transfer (h : Guided o f) (e : f.Homotopic g) : Guided o g := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨H⟩ := e
  refine ⟨fun x => (p x).trans (H.evalAt x),fun x => ?_⟩
  obtain ⟨U,hu,hx,q,hq,d⟩ := hp x
  refine ⟨U,hu,hx,fun y => (q y).trans (H.evalAt y.val),?_,
    fun y => (d y).hcomp (.refl _)⟩
  refine Path.trans_continuous_family q hq (fun y => H.evalAt y.val) ?_
  exact H.continuous.comp (continuous_snd.prodMk continuous_fst.subtype_val)

variable {x : X} (f : C(X,Y)) (a : Path x x)

def rest (t : I) : Path (f (a t)) (f x) where
  toFun s := f (a (Icc.convexComb t 1 s))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

lemma rest_cont : Continuous (fun z : I × I => rest f a z.1 z.2) :=
  f.continuous.comp (a.continuous.comp
    (Icc.continuous_convexComb_prod.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))

variable (p : ∀ y, Path o (f y))

def follow (t : I) : Path o (f x) := (p (a t)).trans (rest f a t)

lemma follow_zero : follow f a p 0 = (p x).trans (a.map f.continuous) := by
  apply Path.ext
  funext s
  rw [follow,Path.trans_apply,Path.trans_apply]
  split
  · exact congrArg (fun y => p y _) a.source
  simp only [rest,Path.coe_mk',ContinuousMap.coe_mk,Icc.convexComb_zero_one]
  rfl

lemma follow_one : follow f a p 1 = (p x).trans (Path.refl _) := by
  apply Path.ext
  funext s
  rw [follow,Path.trans_apply,Path.trans_apply]
  split
  · exact congrArg (fun y => p y _) a.target
  simp only [rest,Path.coe_mk',ContinuousMap.coe_mk,Icc.convexComb_eq,a.target]
  rfl

lemma follow_segment {U : Set X} (q : ∀ y : U, Path o (f y.val))
    (hq : Continuous (fun z : U × I => q z.1 z.2)) (d : ∀ y, (p y.val).Homotopic (q y))
    {u v : I} (le : u ≤ v) (h : Icc u v ⊆ a ⁻¹' U) :
    (follow f a p u).Homotopic (follow f a p v) := by
  let t := Icc.convexComb u v
  have ht : Continuous t := by unfold t; fun_prop
  let y (s : I) : U := ⟨a (t s),h ⟨Icc.le_convexComb le s,Icc.convexComb_le le s⟩⟩
  have hy : Continuous y := (a.continuous.comp ht).subtype_mk _
  let r (s : I) := (q (y s)).trans (rest f a (t s))
  have hr : Continuous (fun z : I × I => r z.1 z.2) :=
    Path.trans_continuous_family (fun s => q (y s)) (hq.comp (hy.prodMap continuous_id)) (fun s => rest f a (t s))
      ((rest_cont f a).comp (ht.prodMap continuous_id))
  have eq (s : I) : (follow f a p (t s)).Homotopic (r s) := (d (y s)).hcomp (.refl _)
  have e := (eq 0).trans ((family r hr).trans (eq 1).symm)
  simpa only [t,Icc.convexComb_zero,Icc.convexComb_one] using e

end FiniteOrderTools.FiniteGerms.RankOne
