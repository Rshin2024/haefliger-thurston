import Ortho.TransportMap

/-!
# Homotopy equivalences act on homotopy groups at every basepoint

The forward maps are postcomposition on actual based cubes. Both homotopies
of a homotopy equivalence may move the basepoint. The result includes the
set of path components in degree zero and the group in every positive degree.
-/

noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology
open Transport

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Postcompose based cubes and their homotopies relative to the boundary. -/
def piMap (f : C(X,Y)) (x : X) (k : ℕ) : π_ k X x → π_ k Y (f x) :=
  Quotient.map (post f) (fun _ _ h => post_rel f h)

theorem piMap_mk (f : C(X,Y)) (x : X) (k : ℕ) (p : GenLoop (Fin k) X x) :
    piMap f x k (Quotient.mk' p) = Quotient.mk' (post f p) := rfl

theorem piMap_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (k : ℕ) (p : π_ k X x) :
    piMap (g.comp f) x k p = piMap g (f x) k (piMap f x k p) := by
  obtain ⟨p⟩ := p
  rfl

theorem piMap_homotopic_id {h : C(X,X)} (hh : h.Homotopic (ContinuousMap.id X))
    (x : X) (k : ℕ) : Function.Bijective (piMap h x k) := by
  obtain ⟨H⟩ := hh
  constructor
  · rintro ⟨p⟩ ⟨q⟩ he
    exact Quotient.sound (post_reflects H (Quotient.exact he))
  · rintro ⟨p⟩
    obtain ⟨q,hq⟩ := post_onto (x:=x) H p
    exact ⟨Quotient.mk' q, Quotient.sound hq⟩

theorem piMap_injective (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (k : ℕ) :
    Function.Injective (piMap e.toFun x k) := by
  intro p q hp
  apply (piMap_homotopic_id e.left_inv x k).1
  rw [piMap_comp, piMap_comp, hp]

theorem piMap_bijective (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (k : ℕ) :
    Function.Bijective (piMap e.toFun x k) := by
  refine ⟨piMap_injective e x k, ?_⟩
  intro y
  obtain ⟨z,hz⟩ := (piMap_homotopic_id e.left_inv x k).2 (piMap e.invFun (e x) k y)
  refine ⟨z, piMap_injective e.symm (e x) k ?_⟩
  exact (piMap_comp e.toFun e.invFun x k z).symm.trans hz

/-- The induced bijection of based classes, including degree zero. -/
def piEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (k : ℕ) :
    π_ k X x ≃ π_ k Y (e x) :=
  Equiv.ofBijective (piMap e.toFun x k) (piMap_bijective e x k)

theorem piEquiv_mk (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (k : ℕ)
    (p : GenLoop (Fin k) X x) :
    piEquiv e x k (Quotient.mk' p) = Quotient.mk' (post e.toFun p) := rfl

/-- Postcomposition preserves loop multiplication in each positive degree. -/
def piMulEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (k : ℕ) [NeZero k] :
    π_ k X x ≃* π_ k Y (e x) := by
  refine { toEquiv := piEquiv e x k, map_mul' := ?_ }
  rintro ⟨a⟩ ⟨b⟩
  have h := HomotopyGroup.mul_spec (i := (0 : Fin k)) (p := a) (q := b)
  have h' := HomotopyGroup.mul_spec (i := (0 : Fin k)) (p := post e.toFun a)
    (q := post e.toFun b)
  refine (congrArg (piEquiv e x k) h).trans (Eq.trans ?_ h'.symm)
  exact congrArg Quotient.mk' (post_transAt e.toFun 0 b a)

/-- Additive form of the induced isomorphism for rank comparisons. -/
def piAddEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (m : ℕ) :
    Additive (π_ (m+2) X x) ≃+ Additive (π_ (m+2) Y (e x)) :=
  MulEquiv.toAdditive (piMulEquiv e x (m+2))

#print axioms piEquiv
#print axioms piMulEquiv
#print axioms piAddEquiv

end RegularityProfile.Ortho

