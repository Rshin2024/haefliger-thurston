import FiniteCritical.HurFaces

/-!
The finite coproduct of the faces maps onto the boundary by a
quotient map. Agreement at their intersections is the only needed
hypothesis on the target space.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

namespace SphereGlue

abbrev Edge (k : ℕ) := {z : S (k+1) // Rim z}

def cover (k : ℕ) : C(Fin (k+2) × S k,Edge k) :=
  ⟨fun x => ⟨insert x.1 x.2,x.1,insert_zero _ _⟩,
    continuous_prod_of_discrete_left.mpr fun i => (insert i).continuous.subtype_mk _⟩

lemma cover_quotient (k : ℕ) : Topology.IsQuotientMap (cover k) := by
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ (cover k).continuous
  intro w
  obtain ⟨i,z,e⟩ := rim_insert w.property
  exact ⟨(i,z),Subtype.ext e⟩

variable {Y : Type} [TopologicalSpace Y] {y : Y}
    {f : Fin (k+2) → C(S k,Y)}

def pieces (f : Fin (k+2) → C(S k,Y)) : C(Fin (k+2) × S k,Y) :=
  ⟨fun x => f x.1 x.2,continuous_prod_of_discrete_left.mpr fun i => (f i).continuous⟩

lemma agree (hf : ∀ i, Based y (f i)) {i j : Fin (k+2)} {z w : S k}
    (h : insert i z = insert j w) : f i z = f j w := by
  by_cases a : i=j
  · subst j
    exact congrArg (f i) (insert_injective _ h)
  have b : Rim z := rim_other (j:=j) (by rw [h,insert_zero]) (Ne.symm a)
  have c : Rim w := rim_other (j:=i) (by rw [← h,insert_zero]) a
  exact (hf i z b).trans (hf j w c).symm

lemma descends (hf : ∀ i, Based y (f i)) :
    Function.FactorsThrough (pieces f) (cover k) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  exact agree hf (i:=i) (z:=z) (j:=j) (w:=w) (congrArg Subtype.val h)

def glue (hf : ∀ i, Based y (f i)) : C(Edge k,Y) :=
  (cover_quotient k).lift (pieces f) (descends hf)

lemma eval (hf : ∀ i, Based y (f i)) (i : Fin (k+2)) (z : S k) :
    glue hf (cover k (i,z)) = f i z :=
  ContinuousMap.congr_fun ((cover_quotient k).lift_comp (pieces f) (descends hf)) (i,z)

end SphereGlue

end FiniteOrderTools.Hur

