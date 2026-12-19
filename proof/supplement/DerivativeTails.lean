import CellsHomotopy
import DirectSpheres

/-!
# Paths with a specified terminal point

The space of paths ending at v is contractible. The two endpoint caps
of a prism can thus be filled together with any compatible boundary family.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells
variable {Y : Type} [TopologicalSpace Y] {v : Y}

abbrev Ending (v : Y) := {p : C(I,Y) // p 1 = v}

def stop (v : Y) : Ending v := ⟨ContinuousMap.const _ v,rfl⟩

def run (v : Y) : C((I × Ending v) × I,Y) where
  toFun p := p.1.2.val (Set.Icc.convexComb p.1.1 1 p.2)
  continuous_toFun := continuous_fst.snd.subtype_val.eval
    (Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.fst.prodMk (continuous_const.prodMk continuous_snd)))

def shorten (v : Y) : C(I × Ending v,Ending v) where
  toFun p := ⟨(run v).curry p,by
    change p.2.val (Set.Icc.convexComb p.1 1 1) = v
    rw [Set.Icc.convexComb_one,p.2.property]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (run v).curry.continuous

lemma shorten_at (p : Ending v) (s t : I) :
    (shorten v (s,p)).val t = p.val (Set.Icc.convexComb s 1 t) := rfl

lemma short_zero (p : Ending v) : shorten v (0,p) = p :=
  Subtype.ext (ContinuousMap.ext fun t => congrArg p.val (Set.Icc.convexComb_zero_one t))

lemma short_one (p : Ending v) : shorten v (1,p) = stop v :=
  Subtype.ext (ContinuousMap.ext fun t =>
    (congrArg p.val (Set.Icc.convexComb_eq (1:I) t)).trans p.property)

lemma short_begin (p : Ending v) (s : I) : (shorten v (s,p)).val 0 = p.val s :=
  congrArg p.val (Set.Icc.convexComb_zero s 1)

lemma ending_up (v : Y) (i : ℕ) : Direct.UpTo (Ending v) i := by
  intro j _ f
  refine ⟨stop v,⟨?_⟩⟩
  exact {
    toFun := fun t => shorten v (t.1,f t.2)
    continuous_toFun := (shorten v).continuous.comp (continuous_fst.prodMk
      (f.continuous.comp continuous_snd))
    map_zero_left := fun t => short_zero (f t)
    map_one_left := fun t => short_one (f t) }

lemma endpoint_prism (v : Y) (j : ℕ) :
    Fills (Cells.endpoints (Y:=Ending v)) j :=
  Cells.paths (fun i hi => (ending_up v j).all_points (stop v) i hi)

end HaefligerThurston.DerivativeLift
