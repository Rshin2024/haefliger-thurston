import FiniteDirect.Order
import FiniteDirect.GermStringsArrows
import FiniteDirect.GermStringsDiagram

/-!
# Source, target, multiplication and units in low degrees

The first two degrees give the usual object and arrow spaces. The two
faces of an arrow give its target and source, respectively. The inner
face of a composable pair is their product in that order.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def singleton (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Sequence E 0 ≃ₜ Arrow E where
  toFun a := a.val 0
  invFun a := ⟨fun _ => a,fun i => Fin.elim0 i⟩
  left_inv a := Subtype.ext (funext fun i =>
    congrArg a.val (show (0 : Fin (0+1)) = i from Fin.ext (by omega)))
  right_inv _ := rfl
  continuous_toFun := (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := (continuous_pi fun _ => continuous_id).subtype_mk _

def oneArrow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Strings E 1 ≃ₜ Arrow E := (arrowsHomeo E 0).trans (singleton E)

lemma oneArrow_apply (s : Strings E 1) : oneArrow E s = s.val.2 0 1 := rfl

lemma target_face (s : Strings E 1) :
    objects E (restrictΓ E (0 : Fin 2).succAbove s) = tgt (oneArrow E s) :=
  (s.property.target 0 1).symm

lemma source_face (s : Strings E 1) :
    objects E (restrictΓ E (1 : Fin 2).succAbove s) = src (oneArrow E s) :=
  (s.property.source 0 1).symm

lemma unit_edge (s : Strings E 0) :
    oneArrow E (restrictΓ E (0 : Fin 1).predAbove s) = unit (objects E s) :=
  s.property.identity 0

lemma middle_face (s : Strings E 2) :
    RepresentsProduct ((arrowsHomeo E 1 s).val 0) ((arrowsHomeo E 1 s).val 1)
      (oneArrow E (restrictΓ E (1 : Fin 3).succAbove s)) :=
  s.property.product 0 1 2

lemma normal_arrow (s : Strings E 1) :
    edgesG (normalSimplex E 1 s) 0 = derivative (oneArrow E s) := rfl

lemma normal_arrows (s : Strings E (k+1)) (i : Fin (k+1)) :
    edgesG (normalSimplex E (k+1) s) i = derivative ((arrowsHomeo E k s).val i) := rfl

omit [FiniteDirect.Regularity] in
lemma middle_group {G : Type} [Group G] [TopologicalSpace G] (s : Lists G 2) :
    edgesG (restrictG G (1 : Fin 3).succAbove s) 0 = edgesG s 1 * edgesG s 0 :=
  s.property.product 0 1 2

end Nerve
end FiniteOrderTools.FiniteGerms
