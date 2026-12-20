import FiniteDirect.StripPart

/-! Exact support control for the inclusion of a simplicial subobject. -/
noncomputable section
namespace FiniteOrderTools.Strip
open Finsupp

variable {X Y : Obj} {k N : ℕ}

lemma Map.push_eq (f : Map X Y) (z : X.Ch k) :
    f.push k z = mapDomain f.app z := by
  apply Obj.on_support (f.push k) (lmapDomain ℤ ℤ f.app) z
  intro x _
  rw [Map.push_gen,lmapDomain_apply,Obj.gen,Obj.gen,mapDomain_single]

namespace Part
variable {P Q : Part X}

lemma incl_injective (P : Part X) (k : ℕ) : Function.Injective (P.incl.push k) := by
  intro u v e
  rw [Map.push_eq,Map.push_eq] at e
  exact mapDomain_injective (f:=P.incl.app (k:=k)) (fun _ _ h => Subtype.ext h) e

lemma support_iff {z : X.Ch k} :
    P.Support z ↔ ∃ w : P.obj.Ch k, P.incl.push k w = z := by
  simp only [Map.push_eq]
  have hi : Function.Injective (P.incl.app (k:=k)) := fun _ _ h => Subtype.ext h
  rw [←show z ∈ Set.range (mapDomain (P.incl.app (k:=k))) ↔
    ∃ w : P.obj.Ch k, mapDomain P.incl.app w = z from Iff.rfl,
    mem_range_mapDomain_iff _ hi]
  constructor
  · intro h x hx
    by_contra e
    exact hx ⟨⟨x,h x (mem_support_iff.mpr e)⟩,rfl⟩
  · intro h x hx
    by_contra e
    apply mem_support_iff.mp hx
    apply h
    rintro ⟨y,rfl⟩
    exact e y.property

lemma support_incl (P : Part X) (z : P.obj.Ch k) : P.Support (P.incl.push k z) :=
  support_iff.mpr ⟨z,rfl⟩

lemma support_zero (P : Part X) (k : ℕ) : P.Support (0 : X.Ch k) :=
  support_iff.mpr ⟨0,map_zero _⟩

lemma Support.mono {z : X.Ch k} (h : P.Support z)
    (e : ∀ x : X.simplex k, P.mem x → Q.mem x) : Q.Support z :=
  fun x hx => e x (h x hx)

lemma Support.add {u v : X.Ch k} (hu : P.Support u) (hv : P.Support v) :
    P.Support (u+v) := by
  obtain ⟨a,rfl⟩ := support_iff.mp hu
  obtain ⟨b,rfl⟩ := support_iff.mp hv
  exact support_iff.mpr ⟨a+b,map_add _ _ _⟩

lemma Support.sub {u v : X.Ch k} (hu : P.Support u) (hv : P.Support v) :
    P.Support (u-v) := by
  obtain ⟨a,rfl⟩ := support_iff.mp hu
  obtain ⟨b,rfl⟩ := support_iff.mp hv
  exact support_iff.mpr ⟨a-b,map_sub _ _ _⟩

lemma Support.neg {z : X.Ch k} (h : P.Support z) : P.Support (-z) := by
  obtain ⟨a,rfl⟩ := support_iff.mp h
  exact support_iff.mpr ⟨-a,map_neg _ _⟩

lemma Support.d {z : X.Ch (k+1)} (h : P.Support z) : P.Support (X.d k z) := by
  obtain ⟨a,rfl⟩ := support_iff.mp h
  exact support_iff.mpr ⟨P.obj.d k a,(P.incl.d_push a).symm⟩

lemma Support.split {z : X.Ch k} (h : (P.union Q).Support z) :
    ∃ u v : X.Ch k, P.Support u ∧ Q.Support v ∧ u+v=z := by
  classical
  refine ⟨z.filter P.mem,z.filter (fun x => ¬ P.mem x),?_,?_,filter_add_filter_not _ _⟩
  · intro x hx
    rw [support_filter,Finset.mem_filter] at hx
    exact hx.2
  · intro x hx
    rw [support_filter,Finset.mem_filter] at hx
    exact (show P.mem x ∨ Q.mem x from h x hx.1).resolve_left hx.2

theorem acyclic_iff : P.AcyclicOn N ↔ Acyclic P.obj N := by
  constructor
  · intro h p hp z hz
    obtain ⟨w,hw,e⟩ := h p hp _ (P.support_incl z) (by rw [Map.d_push,hz,map_zero])
    obtain ⟨v,rfl⟩ := support_iff.mp hw
    exact ⟨v,P.incl_injective _ ((P.incl.d_push v).symm.trans e)⟩
  · intro h p hp z hz e
    obtain ⟨v,rfl⟩ := support_iff.mp hz
    rw [Map.d_push] at e
    obtain ⟨w,hw⟩ := h p hp v (P.incl_injective _ (e.trans (map_zero _).symm))
    exact ⟨_,P.support_incl w,by rw [Map.d_push,hw]⟩

end Part
end FiniteOrderTools.Strip
