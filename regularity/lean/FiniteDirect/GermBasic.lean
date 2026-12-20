import FiniteDirect.Order
import FiniteCritical.HurFaces
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Representatives of germs of local diffeomorphisms of class Cʳ.
The regularity parameter fixes a positive integer r. The map and its
inverse have that regularity on their open domains. The germ relation
only uses values near a point of the source. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

structure Chart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  map : OpenPartialHomeomorph E E
  smooth : ContDiffOn ℝ FiniteDirect.order map map.source
  back : ContDiffOn ℝ FiniteDirect.order map.symm map.target

def Chart.unit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Chart E :=
  ⟨OpenPartialHomeomorph.refl _,contDiffOn_id,contDiffOn_id⟩

def Chart.inverse (f : Chart E) : Chart E := ⟨f.map.symm,f.back,f.smooth⟩

def Chart.thenMap (f g : Chart E) : Chart E :=
  ⟨f.map.trans g.map,g.smooth.comp_inter f.smooth,
    f.back.comp_inter g.back⟩

abbrev Samples (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Σ f : Chart E, ↥f.map.source

def same (a b : Samples E) : Prop :=
  a.2.val = b.2.val ∧ a.1.map =ᶠ[𝓝 a.2.val] b.1.map

def relations (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Setoid (Samples E) where
  r := same
  iseqv := by
    refine ⟨fun _ => ⟨rfl,EventuallyEq.rfl⟩,?_,?_⟩
    · intro a b h
      exact ⟨h.1.symm,by rw [←h.1];exact h.2.symm⟩
    intro a b c h h'
    exact ⟨h.1.trans h'.1,h.2.trans (by rw [h.1]; exact h'.2)⟩

/-- Topology is the quotient of the disjoint sum of the chart domains. -/
abbrev Arrow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Quotient (relations E)

def germ (f : Chart E) (x : E) (h : x ∈ f.map.source) : Arrow E :=
  Quotient.mk (relations E) ⟨f,x,h⟩

lemma germ_eq {f g : Chart E} {x y : E} {h : x ∈ f.map.source} {j : y ∈ g.map.source} :
    germ f x h = germ g y j ↔ x = y ∧ f.map =ᶠ[𝓝 x] g.map := Quotient.eq

lemma represent (a : Arrow E) : ∃ (f : Chart E) (x : E) (h : x ∈ f.map.source),
    germ f x h = a := by
  obtain ⟨⟨f,x,h⟩,rfl⟩ := Quotient.exists_rep a
  exact ⟨f,x,h,rfl⟩

def src : Arrow E → E := Quotient.lift (fun a : Samples E => a.2.val) (fun _ _ h => h.1)

def tgt : Arrow E → E :=
  Quotient.lift (fun a : Samples E => a.1.map a.2.val)
    fun _ b h => h.2.eq_of_nhds.trans (congrArg b.1.map h.1)

def unit (x : E) : Arrow E := germ (Chart.unit E) x (Set.mem_univ _)

@[simp] lemma src_germ (f : Chart E) (x : E) (h) : src (germ f x h) = x := rfl
@[simp] lemma tgt_germ (f : Chart E) (x : E) (h) : tgt (germ f x h) = f.map x := rfl

@[simp] lemma src_unit (x : E) : src (unit x) = x := rfl
@[simp] lemma tgt_unit (x : E) : tgt (unit x) = x := rfl

def sheet (f : Chart E) (x : f.map.source) : Arrow E := germ f x.val x.property

lemma sheet_continuous (f : Chart E) : Continuous (sheet f) :=
  (continuous_quotient_mk' (s:=relations E)).comp
    (continuous_sigmaMk («σ» := fun e : Chart E => ↥e.map.source) (i:=f))

lemma continuous_on_sheets {Y : Type} [TopologicalSpace Y] {F : Arrow E → Y} :
    Continuous F ↔ ∀ f, Continuous (fun x => F (sheet f x)) := by
  rw [(isQuotientMap_quotient_mk' (s:=relations E)).continuous_iff,continuous_sigma_iff]
  rfl

@[fun_prop] lemma continuous_src : Continuous (src (E:=E)) :=
  continuous_on_sheets.mpr fun _ => continuous_subtype_val

@[fun_prop] lemma continuous_tgt : Continuous (tgt (E:=E)) :=
  continuous_on_sheets.mpr fun f => continuousOn_iff_continuous_domRestrict.mp f.map.continuousOn

@[fun_prop] lemma continuous_unit : Continuous (unit (E:=E)) :=
  (sheet_continuous (Chart.unit E)).comp
    (continuous_id.subtype_mk fun x => Set.mem_univ x)

end FiniteOrderTools.FiniteGerms
