import TransportCore.DiagramFamily
import TransportCore.WallTransfer

/-! Normalized chains on all parametrized families. An adjacent
repetition means the whole parametrization factors through
the corresponding affine degeneracy. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} {π : G → A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


abbrev Cell {G A : Type} (π : G → A) := Σ n : ℕ, Family π (Fin n)

def label (F : Family π X) (v : List X) : Cell π := ⟨v.length,F.pull v.get⟩

lemma vector (v : Fin n → X) (F : Family π X) :
    label F (List.ofFn v) = ⟨n,F.pull v⟩ := by
  unfold label
  generalize u : (List.ofFn v) = w
  have e : w.length = n := u ▸ List.length_ofFn
  subst n
  have t : v = w.get := by
    apply List.ofFn_injective
    rw [u,List.ofFn_get]
  rw [t]

lemma label_map (F : Family π Y) (f : X → Y) (v : List X) :
    label F (v.map f) = label (F.pull f) v := by
  conv_lhs => rw [←List.ofFn_get v,List.map_ofFn,vector]
  rfl

def whole (n : ℕ) := List.ofFn (id : Fin n → Fin n)

lemma standard (F : Family π (Fin n)) : label F (whole n) = ⟨n,F⟩ := by
  rw [whole,vector,Family.pull_id]

lemma label_whole (v : List X) : (whole v.length).map v.get = v := by
  rw [whole,List.map_ofFn,Function.comp_id,List.ofFn_get]

def erased (e : Cell π) : Prop :=
  ∃ (X : Type) (F : Family π X) (l : List X), (l=[] ∨ Degenerate l) ∧ e = label F l

def null (π : G → A) := AddSubgroup.closure
  {a : FreeAbelianGroup (Cell π) | ∃ e, erased e ∧ a = FreeAbelianGroup.of e}

abbrev Chains (π : G → A) := FreeAbelianGroup (Cell π) ⧸ null π

def generator (v : Cell π) : Chains π := QuotientAddGroup.mk' _ (FreeAbelianGroup.of v)

lemma erase {v : Cell π} (t : erased v) : generator v = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨v,t,rfl⟩)

variable [AddCommGroup V]

def applyCell (f : Cell π → V) (e : ∀ c, erased c → f c = 0) : Chains π →+ V :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨c,h,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [FreeAbelianGroup.lift_apply_of,e _ h])

lemma apply_gen (f : Cell π → V) (e : ∀ c, erased c → f c = 0) (c : Cell π) :
    applyCell f e (generator c) = f c := FreeAbelianGroup.lift_apply_of _ _

end FiniteOrderTools.Diagram
