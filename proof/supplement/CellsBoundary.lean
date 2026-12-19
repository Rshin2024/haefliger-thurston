import CellsOrbit

/-! Extension over a product of two cells, relative to its boundary.
The extra parameter P is kept throughout the extension. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

variable {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {j n : ℕ}

def FamilyFills (Y P : Type) [TopologicalSpace Y] [TopologicalSpace P] (j : ℕ) : Prop :=
  ∀ f : C(Skin j × P,Y), ∃ g : C(Cell j × P,Y),
    ∀ t p, g (inc j t,p) = f (t,p)

/-- The subspace boundary in closed-cell coordinates. -/
abbrev Edge (k : ℕ) := {u : Cell k // ‖u.val‖ = 1}

def edge (j : ℕ) : Skin j ≃ₜ Edge j where
  toFun u := ⟨inc j u,by
    change ‖u.val‖ = 1
    simpa only [mem_sphere,dist_zero_right] using u.property⟩
  invFun u := ⟨u.val.val,by rw [mem_sphere,dist_zero_right,u.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (inc j).continuous.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_val.subtype_mk _

lemma boundary_point {u : Cell j} (h : ‖u.val‖ = 1) : ∃ t, inc j t = u :=
  ⟨(edge j).symm ⟨u,h⟩,rfl⟩

abbrev RimBox (j n : ℕ) :=
  {z : Cell j × Cell n // ‖z.1.val‖=1 ∨ ‖z.2.val‖=1}

def Pairing (e : Cell (j+n) ≃ₜ Cell j × Cell n) : Prop :=
  ∀ z, ‖z.val‖ = 1 ↔ ‖(e z).1.val‖=1 ∨ ‖(e z).2.val‖=1

def rimMap (e : Cell (j+n) ≃ₜ Cell j × Cell n) (h : Pairing e) :
    Skin (j+n) → RimBox j n :=
  fun t => ⟨e (inc _ t),(h _).mp ((edge _ t).property)⟩

lemma boundary_extend (h : FamilyFills Y P (j+n))
    (e : Cell (j+n) ≃ₜ Cell j × Cell n) (he : Pairing e)
    (f : C(RimBox j n × P,Y)) :
    ∃ g : C((Cell j × Cell n) × P,Y), ∀ t : RimBox j n, ∀ p, g (t.val,p) = f (t,p) := by
  have hw : Continuous (rimMap e he) :=
    (e.continuous.comp (inc _).continuous).subtype_mk _
  let b : C(Skin (j+n) × P,Y) :=
    f.comp ⟨fun z => (rimMap e he z.1,z.2),
      (hw.comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨g,hg⟩ := h b
  let v : C((Cell j × Cell n) × P,Y) :=
    g.comp ⟨fun z => (e.symm z.1,z.2),
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨v,fun t p => ?_⟩
  have hq : ‖(e.symm t.val).val‖ = 1 := by
    rw [he _,e.apply_symm_apply]
    exact t.property
  obtain ⟨u,hu⟩ := boundary_point hq
  have hu' : rimMap e he u = t :=
    Subtype.ext ((congrArg e hu).trans (e.apply_symm_apply _))
  change g (e.symm t.val,p) = f (t,p)
  rw [←hu,hg]
  exact congrArg (fun z => f (z,p)) hu'

end HaefligerThurston.Cells
