import FiniteDirect.Order
import FiniteDirect.RankOnePath
import FiniteDirect.ReadCutOrder

/-! Straight paths and triangular homotopies in a weighted framed simplex. -/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.RankOne
open Hur
open scoped Topology unitInterval

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

abbrev corner (i : IX m) : S m := stdSimplex.vertex i

def lerp (u v : S m) (t : I) : S m :=
  ⟨(1-t.val) • u.val + t.val • v.val,
    convex_stdSimplex ℝ _ u.property v.property (unitInterval.one_minus_nonneg t)
      t.property.1 (sub_add_cancel _ _)⟩

lemma lerp_val (u v : S m) (t : I) (i : IX m) :
    (lerp u v t).val i = (1-t.val)*u.val i + t.val*v.val i := rfl

@[simp] lemma lerp_zero (u v : S m) : lerp u v 0 = u := by simp [lerp]
@[simp] lemma lerp_one (u v : S m) : lerp u v 1 = v := by simp [lerp]
@[simp] lemma lerp_self (u : S m) (t : I) : lerp u u t = u := by
  simp [lerp,←add_smul]

lemma lerp_cont {u v : X → S m} {t : X → I}
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun x => lerp (u x) (v x) (t x)) :=
  ((continuous_const.sub ht.subtype_val).smul hu.subtype_val |>.add
    (ht.subtype_val.smul hv.subtype_val)).subtype_mk _

def line (u v : S m) : Path u v where
  toFun := lerp u v
  continuous_toFun := lerp_cont continuous_const continuous_const continuous_id
  source' := lerp_zero _ _
  target' := lerp_one _ _

lemma simplex_homotopy {u v : S m} (p q : Path u v) : p.Homotopic q := by
  let H (t : I) : Path u v := {
    toFun := fun r => lerp (p r) (q r) t
    continuous_toFun := lerp_cont p.continuous q.continuous continuous_const
    source' := by simp
    target' := by simp }
  have h := family H (lerp_cont (p.continuous.comp continuous_snd)
    (q.continuous.comp continuous_snd) continuous_fst)
  have e : H 0 = p := Path.ext (funext fun _ => lerp_zero _ _)
  have g : H 1 = q := Path.ext (funext fun _ => lerp_one _ _)
  rwa [e,g] at h

variable [FiniteDirect.Regularity]

def draw (s : FramedString n m) : C(S m,Framed n) :=
  ⟨s.point,FramedString.continuous_point (fun _ => s) id continuous_const
    (fun _ => continuous_const) continuous_id⟩

def arc (s : FramedString n m) (u v : S m) : Path (s.point u) (s.point v) :=
  (line u v).map (draw s).continuous

lemma arc_apply (s : FramedString n m) (u v : S m) (t : I) :
    arc s u v t = s.point (lerp u v t) := rfl

lemma arc_triangle (s : FramedString n m) (u v w : S m) :
    ((arc s u v).trans (arc s v w)).Homotopic (arc s u w) := by
  have h := (simplex_homotopy ((line u v).trans (line v w)) (line u w)).map (draw s)
  rw [Path.map_trans] at h
  exact h

lemma arc_cont (s : X → FramedString n m) {u v : X → S m}
    (h : Continuous (fun x => (s x).str)) (g : ∀ i, Continuous (fun x => (s x).M i))
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z : X × I => arc (s z.1) (u z.1) (v z.1) z.2) :=
  FramedString.continuous_point (fun z : X × I => s z.1) _ (h.comp continuous_fst)
    (fun i => (g i).comp continuous_fst)
    (lerp_cont (hu.comp continuous_fst) (hv.comp continuous_fst) continuous_snd)

end FiniteOrderTools.FiniteGerms.RankOne
