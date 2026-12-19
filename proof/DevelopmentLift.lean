import PathsBatchComplex
import FourierVerticalPreserve

/-! A pointwise section on the small torus chart. Outside this chart
its values play no role. The product formula is asserted only for
two controlled factors. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

abbrev transformation (ι : Type) [Fintype ι] := Function.End (UnitAddTorus ι)
abbrev principal (ι : Type) [Fintype ι] := MonoidHom.id (Equiv.Perm (Space ι))
abbrev image (g : Lifts ι) := Graph.act ι ((torus ι).ρ g)

def select (u : transformation ι) : Equiv.Perm (Space ι) :=
  if h : ∃ g : Lifts ι, SmallLift g ∧ image g = u then h.choose.val else 1

lemma select_eq {g : Lifts ι} (h : SmallLift g) : select (image g) = g.val := by
  have e : ∃ k : Lifts ι, SmallLift k ∧ image k = image g := ⟨g,h,rfl⟩
  rw [select,dite_eq_left e]
  exact congrArg Subtype.val ((torus ι).small_injective
    (Graph.injective ι e.choose_spec.2) e.choose_spec.1 h)

def Small (u : transformation ι) := ∃ g : Lifts ι, torusGauge g 1 ≤ 1/8 ∧ image g = u

lemma select_mul {u v : transformation ι} (x : Small u) (y : Small v) :
    select (u*v) = select u * select v := by
  obtain ⟨g,hg,rfl⟩ := x
  obtain ⟨k,hk,rfl⟩ := y
  have s := Graph.Sheet.close hg
  have t := Graph.Sheet.close hk
  have e : image g*image k = image (g*k) := by rw [image,image,image,map_mul,map_mul]
  rw [e,select_eq ((Graph.Sheet.close_mul s t).mono (by norm_num)),
    select_eq (s.mono (by norm_num)),select_eq (t.mono (by norm_num))]
  rfl

def raise (F : Family (Graph.act ι) X) : Family (principal ι) X where
  vertex x := select (Graph.act ι (F.vertex x))
  value t := select (F.value t)
  valid x := by rw [F.valid];rfl

def small (F : Family (Graph.act ι) X) := ∀ t, Small (F.value t)

lemma join {F : Family (Graph.act ι) X} {G : Family (Graph.act ι) Y}
    (h : small F) (k : small G) : raise (F.join G) = (raise F).join (raise G) := by
  have w (u : X) : Small (Graph.act ι (F.vertex u)) := by rw [←F.valid];exact h _
  have v (u : Y) : Small (Graph.act ι (G.vertex u)) := by rw [←G.valid];exact k _
  apply Family.ext
  · funext i
    change select (Graph.act ι (F.vertex i.1*G.vertex i.2)) = _
    rw [map_mul,select_mul (w _) (v _)]
    rfl
  · exact funext fun t => select_mul (h _) (k _)

end HaefligerThurston.Development
