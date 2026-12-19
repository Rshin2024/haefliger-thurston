import CellsBoundary
import CellsSum

/-! Agreement over the two closed pieces of the product boundary. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

variable {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {j n : ℕ}

namespace RimBox

abbrev Parts (j n : ℕ) (P : Type) := (Skin j × Cell n) × P ⊕ (Cell j × Skin n) × P

def first (t : Skin j) (v : Cell n) : RimBox j n := ⟨(inc j t,v),.inl (edge _ t).property⟩
def second (u : Cell j) (s : Skin n) : RimBox j n := ⟨(u,inc n s),.inr (edge _ s).property⟩

def patch (j n : ℕ) (P : Type) [TopologicalSpace P] :
    C(Parts j n P,RimBox j n × P) :=
  ⟨Sum.elim (fun z => (first z.1.1 z.1.2,z.2))
    (fun z => (second z.1.1 z.1.2,z.2)),by
    apply continuous_sum_dom.mpr
    constructor
    · change Continuous (fun z : (Skin j × Cell n) × P => (first z.1.1 z.1.2,z.2))
      unfold first
      fun_prop
    change Continuous (fun z : (Cell j × Skin n) × P => (second z.1.1 z.1.2,z.2))
    unfold second
    fun_prop⟩

lemma quotient (j n : ℕ) (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] :
    Topology.IsQuotientMap (patch j n P) := by
  refine .of_surjective_continuous ?_ (patch j n P).continuous
  rintro ⟨⟨⟨u,v⟩,h⟩,p⟩
  change ‖u.val‖ = 1 ∨ ‖v.val‖ = 1 at h
  rcases h with h|h
  · obtain ⟨s,rfl⟩ := boundary_point h
    exact ⟨.inl ((s,v),p),rfl⟩
  obtain ⟨t,rfl⟩ := boundary_point h
  exact ⟨.inr ((u,t),p),rfl⟩

variable (f : C((Skin j × Cell n) × P,Y)) (g : C((Cell j × Skin n) × P,Y))

def parts : C(Parts j n P,Y) :=
  ⟨Sum.elim f g,continuous_sum_dom.mpr ⟨f.continuous,g.continuous⟩⟩

lemma inc_injective (j : ℕ) : Function.Injective (inc j) :=
  fun _ _ h => (edge j).injective (Subtype.ext h)

lemma compatible (h : ∀ t s p, f ((t,inc n s),p) = g ((inc j t,s),p)) :
    Function.FactorsThrough (parts f g) (patch j n P) := by
  intro a b he
  have e := congrArg (fun z : RimBox j n × P => (z.1.val,z.2)) he
  rcases a with ⟨⟨t,v⟩,p⟩|⟨⟨u,s⟩,p⟩ <;> rcases b with ⟨⟨t',v'⟩,p'⟩|⟨⟨u',s'⟩,p'⟩
  · change ((inc j t,v),p) = ((inc j t',v'),p') at e
    obtain ⟨w,rfl⟩ := Prod.mk.inj e
    obtain ⟨wt,rfl⟩ := Prod.mk.inj w
    obtain rfl := inc_injective _ wt
    rfl
  · change ((inc j t,v),p) = ((u',inc n s'),p') at e
    obtain ⟨w,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
    exact h _ _ _
  · change ((u,inc n s),p) = ((inc j t',v'),p') at e
    obtain ⟨w,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
    exact (h _ _ _).symm
  change ((u,inc n s),p) = ((u',inc n s'),p') at e
  obtain ⟨w,rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl,ws⟩ := Prod.mk.inj w
  obtain rfl := inc_injective _ ws
  rfl

lemma fill [CompactSpace P] [T2Space P] (family : FamilyFills Y P (j+n))
    (h : ∀ t s p, f ((t,inc n s),p) = g ((inc j t,s),p)) :
    ∃ H : C((Cell j × Cell n) × P,Y),
      (∀ t v p, H ((inc j t,v),p) = f ((t,v),p)) ∧
      ∀ u s p, H ((u,inc n s),p) = g ((u,s),p) := by
  let q := quotient j n P
  let w := q.lift (parts f g) (compatible f g h)
  obtain ⟨H,hh⟩ := boundary_extend family (splitCell j n) (split_boundary j n) w
  have eq (a : Parts j n P) : w (patch j n P a) = parts f g a :=
    ContinuousMap.congr_fun (q.lift_comp (parts f g) (compatible f g h)) a
  refine ⟨H,?_,?_⟩
  · exact fun t v p => (hh (first t v) p).trans (eq (.inl ((t,v),p)))
  exact fun u s p => (hh (second u s) p).trans (eq (.inr ((u,s),p)))

end RimBox

end HaefligerThurston.Cells
