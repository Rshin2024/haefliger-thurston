import BridgeLocalContraction

/-! The precise integral basis of normalized chains. Membership of
the support is independent of the signed presentation, including
insertions and cancellations of degenerate tuples. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J V : Type} [AddCommGroup V] {n m k r : ℕ}
open scoped Classical


def Clear (v : List G) := v ≠ [] ∧ ¬Degenerate v
abbrev Point (G : Type) := {v : List G // Clear v}

def spot (v : List G) : Point G →₀ ℤ :=
  if h : Clear v then single ⟨v,h⟩ 1 else 0

def exactCoords (G : Type) : Normal G →+ (Point G →₀ ℤ) :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift spot) (by
    have k : degenerateChains G ≤ (FreeAbelianGroup.lift spot).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨l,h,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of]
      exact dite_eq_right (fun t => t.2 h)
    apply (AddSubgroup.closure_le _).mpr
    rintro z (rfl|h)
    · apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of]
      exact dite_eq_right (fun t => t.1 rfl)
    · exact k h)

lemma exact_simplex (v : List G) : exactCoords G (simplex v) = spot v :=
  FreeAbelianGroup.lift_apply_of _ _

lemma removed_zero {v : List G} (e : ¬ Clear v) : simplex v = 0 := by
  by_cases t : v = []
  · rw [t,simplex_nil]
  exact simplex_degenerate (Classical.byContradiction fun l => e ⟨t,l⟩)

abbrev Pin (I G : Type) := I × Point G

def atomOf (t : Pin I G) := single t.1 (simplex t.2.val)

def embed (i : I) : (Point G →₀ ℤ) →+ (Pin I G →₀ ℤ) :=
  liftAddHom (fun v => singleAddHom (i,v))

def pack : Col I G →+ (Pin I G →₀ ℤ) :=
  liftAddHom (fun i => (embed i).comp (exactCoords G))

lemma pack_single (i : I) (l : List G) :
    pack (single i (simplex l)) = embed i (spot l) := by
  rw [pack,liftAddHom_apply_single,AddMonoidHom.comp_apply,exact_simplex]

lemma pack_atom (t : Pin I G) : pack (atomOf t) = single t (1:ℤ) := by
  rw [atomOf,pack_single,spot,dite_eq_left t.2.property,embed,liftAddHom_apply_single]
  rfl

def onPins (f : Pin I G → V) : Col I G →+ V :=
  (linearCombination ℤ f).toAddMonoidHom.comp pack

lemma on_atom (f : Pin I G → V) (t : Pin I G) : onPins f (atomOf t) = f t := by
  rw [onPins,AddMonoidHom.comp_apply,pack_atom,LinearMap.toAddMonoidHom_coe,
    linearCombination_single,one_smul]

end HaefligerThurston.Wall.Tuples.Bridge
