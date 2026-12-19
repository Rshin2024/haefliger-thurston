import OrthoBarEquiv
import SmoothConjecture

/-!
# The smooth conjecture with the orthogonal normal classifier

The equivalence is proved for every homotopy degree, including the
component set. All spaces are the explicit fat bar constructions.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
open scoped Topology unitInterval

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X,Y)) (e : f x = y) {k : ℕ}

def cubeMap (p : GenLoop (Fin k) X x) : GenLoop (Fin k) Y y :=
  ⟨f.comp p.val,fun u hu => (congrArg f (p.property u hu)).trans e⟩

def classes (k : ℕ) : HomotopyGroup.Pi k X x → HomotopyGroup.Pi k Y y :=
  Quotient.map (cubeMap f e) (by
    intro p q a
    change GenLoop.Homotopic p q at a
    obtain ⟨h⟩ := a
    exact ⟨{
      toFun := fun z => f (h z)
      continuous_toFun := f.continuous.comp h.continuous
      map_zero_left := fun t => congrArg f (h.apply_zero t)
      map_one_left := fun t => congrArg f (h.apply_one t)
      prop' := fun t _ ht => congrArg f (h.eq_fst t ht) }⟩)

lemma classes_inverse (g : C(Y,X)) (u : g y = x)
    (h : (ContinuousMap.id X).HomotopyRel (g.comp f) {x}) (a : HomotopyGroup.Pi k X x) :
    classes g u k (classes f e k a) = a := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep a
  symm
  apply Quotient.sound
  change GenLoop.Homotopic p (cubeMap g u (cubeMap f e p))
  exact ⟨{
    toFun := fun z => h (z.1,p z.2)
    continuous_toFun := h.continuous.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
    map_zero_left := fun t => h.apply_zero (p t)
    map_one_left := fun t => h.apply_one (p t)
    prop' := fun s t ht => h.eq_fst s (x:=p t) (p.property t ht) }⟩

end

def homotopyEquiv (n i : ℕ) :
    HomotopyGroup.Pi i (Framed n) (basepoint n) ≃
      HomotopyGroup.Pi i (OrthogonalFiber n) (orthogonalPoint n) where
  toFun := classes (toOrthogonal n) (toOrthogonal_point n) i
  invFun := classes (toLinear n) (toLinear_point n) i
  left_inv := classes_inverse _ _ _ _ (leftHomotopy n)
  right_inv := classes_inverse _ _ _ _ (rightHomotopy n)

def OrthogonalConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup.Pi i (OrthogonalFiber n) (orthogonalPoint n))

theorem orthogonal_iff : OrthogonalConjecture ↔ SmoothConjecture := by
  constructor
  · intro h n hn i hi
    let _ := h n hn i hi
    exact (homotopyEquiv n i).injective.subsingleton
  intro h n hn i hi
  let _ := h n hn i hi
  exact (homotopyEquiv n i).symm.injective.subsingleton

end HaefligerThurston.Geometric.OrthoBar
