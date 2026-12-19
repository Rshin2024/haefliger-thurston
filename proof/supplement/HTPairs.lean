import HTSmooth
import CellsHomotopy

/-!
# Extension and uniqueness for arbitrary relative CW pairs

Use the disk theorem for the existence step with cells through dimension
2n+1. Use the prism theorem for uniqueness with cells through 2n.
The rank-zero fiber even has a pointed contraction in every degree.
-/
noncomputable section
namespace PlainHaefliger
open scoped Topology unitInterval
open HaefligerThurston

namespace Zero

def tails : C((I × Framed 0) × I,BGL 0) where
  toFun t := t.1.2.val.2 (Set.Icc.convexComb t.1.1 1 t.2)
  continuous_toFun := continuous_fst.snd.subtype_val.snd.eval
    (Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.fst.prodMk (continuous_const.prodMk continuous_snd)))

/-- A common shortening of all paths, fixing the constant path. -/
def contract : (ContinuousMap.id (Framed 0)).HomotopyRel
    (ContinuousMap.const _ (basepoint 0)) {basepoint 0} where
  toFun p := ⟨(normalHomeo.symm (p.2.val.2 p.1),tails.curry p),by
    change p.2.val.2 (Set.Icc.convexComb p.1 1 0) =
      normalHomeo (normalHomeo.symm (p.2.val.2 p.1)) ∧
      p.2.val.2 (Set.Icc.convexComb p.1 1 1) = vertex 0
    rw [Set.Icc.convexComb_zero, Set.Icc.convexComb_one, normalHomeo.apply_symm_apply]
    exact ⟨rfl,p.2.property.2⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (normalHomeo.symm.continuous.comp
      (continuous_snd.subtype_val.snd.eval continuous_fst)).prodMk tails.curry.continuous
  map_zero_left z := Subtype.ext (Prod.ext
    ((congrArg normalHomeo.symm z.property.1).trans (normalHomeo.symm_apply_apply z.val.1))
    (ContinuousMap.ext fun t => congrArg z.val.2 (Set.Icc.convexComb_zero_one t)))
  map_one_left z := by
    have e : z.val.2 1 = normalHomeo (basepoint 0).val.1 :=
      z.property.2.trans (basepoint 0).property.1
    exact Subtype.ext (Prod.ext
      ((congrArg normalHomeo.symm e).trans (normalHomeo.symm_apply_apply _))
      (ContinuousMap.ext fun t =>
        (congrArg z.val.2 (Set.Icc.convexComb_eq (1 : I) t)).trans z.property.2))
  prop' := by
    rintro s _ rfl
    have e : vertex 0 = normalHomeo (basepoint 0).val.1 := (basepoint 0).property.1
    exact Subtype.ext (Prod.ext
      ((congrArg normalHomeo.symm e).trans (normalHomeo.symm_apply_apply _)) rfl)

theorem every_degree (k : ℕ) : Direct.UpTo (Framed 0) k := by
  intro j _ f
  exact ⟨basepoint 0, (show (ContinuousMap.id (Framed 0)).Homotopic
    (ContinuousMap.const _ (basepoint 0)) from ⟨contract.toHomotopy⟩).comp
      (ContinuousMap.Homotopic.refl f)⟩

theorem all_points (x : Framed 0) (i : ℕ) :
    Subsingleton (π_ i (Framed 0) x) :=
  (every_degree i).all_points x i le_rfl

end Zero

open Cells Set Topology Metric
variable {n d : ℕ}

theorem all_round (n : ℕ) (j : ℕ) (hj : j ≤ 2*n)
    (f : C(Extension.Sphere j,Framed n)) :
    ∃ g : C(Extension.Ball j,Framed n), ∀ z, g (Geometric.sphereInclusion j z) = f z := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact (Zero.every_degree (2*0)).fills hj f
  exact round_extension n hn j hj f

lemma cells_fill (n : ℕ) : Fills (fun _ : Framed n => ()) (2*n+1) := by
  intro j hj b a _
  cases j with
  | zero =>
    refine ⟨ContinuousMap.const _ (basepoint n),?_,fun _ => Subsingleton.elim _ _⟩
    intro t
    have he : t.val = 0 := Subsingleton.elim _ _
    have e := mem_sphere.mp t.property
    simp [he] at e
  | succ k =>
    let f := a.comp ⟨(rim k).symm,(rim k).symm.continuous⟩
    obtain ⟨g,hg⟩ := all_round n k (by omega) f
    refine ⟨g.comp ⟨round k,(round k).continuous⟩,?_,fun _ => Subsingleton.elim _ _⟩
    intro z
    change g (round k (inc (k+1) z)) = _
    rw [round_inc, hg]
    exact congrArg a ((rim k).symm_apply_apply z)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {A : Set X} [RelCWComplex (univ : Set X) A]

/-- Every map on the base extends, with pointwise equality throughout the base. -/
theorem pair_extension (n : ℕ) (h : Bound (univ : Set X) (2*n+1))
    (f : C(↥A,Framed n)) : ∃ g : C(X,Framed n), ∀ x : A, g x = f x := by
  let u : X → Framed n := Function.extend Subtype.val f (fun _ => basepoint n)
  have eq (x : A) : u x = f x := Subtype.val_injective.extend_apply f _ x
  have hc : ContinuousOn u A := continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr fun x => (eq x).symm)
  have he : Extends A (fun _ : Framed n => ()) (fun _ => ()) u :=
    ⟨hc,fun _ _ => rfl⟩
  obtain ⟨w,hw,c,_⟩ := lift h (cells_fill n) continuousOn_const he
  exact ⟨⟨w,continuousOn_univ.mp c⟩,fun x => (hw x.property).trans (eq x)⟩

/-- Two extensions in the smaller range are homotopic fixing the whole base. -/
theorem pair_uniqueness (n : ℕ) (h : Bound (univ : Set X) (2*n))
    (f g : C(X,Framed n)) (e : Set.EqOn f g A) : f.HomotopicRel g A :=
  Cells.relative h (solution n) f g e

#print axioms Zero.contract
#print axioms Zero.every_degree
#print axioms Zero.all_points
#print axioms all_round
#print axioms cells_fill
#print axioms pair_extension
#print axioms pair_uniqueness

end PlainHaefliger
