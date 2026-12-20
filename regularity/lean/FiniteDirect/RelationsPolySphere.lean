import FiniteDirect.RelationsSphere
import FiniteDirect.RelationsPolyNatural
import FiniteDirect.RelationsPolySmooth
import FiniteDirect.RecoveryConeMatch

/-!
# Gluing polynomial marks on the boundary of a simplex

Two distinct incident facets read a common face, with the same ordering
of its vertices and the same restricted singular map. The naturality of
the marks therefore gives agreement on every fiber of the facet cover.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteOrderTools Hur Hur.SphereGlue FiniteTransport
open scoped Topology

variable {A Y : Type} [TopologicalSpace Y] {k q : ℕ}

lemma restrict_facet (f : C(Edge (k+1),Y)) (i : Fin (k+3)) (v : Fin (k+2)) :
    restrict (facet f i) v.succAboveOrderEmb =
      restrict (facet f (i.succAbove v)) (v.predAbove i).succAboveOrderEmb := by
  apply ContinuousMap.ext
  intro z
  change f (facePoint i (Hur.insert v z)) =
    f (facePoint (i.succAbove v) (Hur.insert (v.predAbove i) z))
  exact congrArg f (Subtype.ext (insert_swap i v z).symm)

lemma marks_insert (g : A → C(Δ q,Y)) (d : C(Δ (k+1),Y))
    (v : Fin (k+2)) (x : Δ k) :
    marks g d (Hur.insert v x).val =
      marks g (restrict d v.succAboveOrderEmb) x.val :=
  marks_map g d v.succAboveOrderEmb x

lemma marks_agree (g : A → C(Δ q,Y)) (f : C(Edge k,Y))
    (i j : Fin (k+2)) (x y : Δ k) (h : facePoint i x = facePoint j y) :
    marks g (facet f i) x.val = marks g (facet f j) y.val := by
  have e : Hur.insert i x = Hur.insert j y := congrArg Subtype.val h
  by_cases hj : j = i
  · subst j
    rw [insert_injective i e]
  cases k with
  | zero =>
    have hx : Rim x := rim_other (j:=j) (by rw [e,insert_zero]) hj
    exact (rim_empty x hx).elim
  | succ k =>
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨z,rfl,rfl⟩ := common_point i v h
    rw [marks_insert,marks_insert,restrict_facet]

theorem sphere_marks {A Y : Type} [Fintype A] [TopologicalSpace Y] {k q : ℕ}
    (g : A → C(Δ q,Y)) (f : C(Edge k,Y)) :
    ∃ a : C(Edge k,Tests A q → ℝ), ∀ i x, a (facePoint i x) = marks g (facet f i) x.val := by
  let u : Fin (k+2) → C(Δ k,Tests A q → ℝ) :=
    fun i => ⟨fun x => marks g (facet f i) x.val,
      (marks_smooth g (facet f i)).continuous.comp continuous_subtype_val⟩
  have h : Function.FactorsThrough (pieces u) (cover k) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    exact marks_agree g f i j x y he
  exact ⟨(cover_quotient k).lift (pieces u) h, fun i x =>
    ContinuousMap.congr_fun ((cover_quotient k).lift_comp (pieces u) h) (i,x)⟩

#print axioms sphere_marks

end FiniteDirect.Recovery.Relations.Poly
