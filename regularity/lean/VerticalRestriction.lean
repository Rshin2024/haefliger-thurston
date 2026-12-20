import VerticalRetract
import FullSlotSource

/-! Signed normalization preserves all the compact and selected
kernels, with arbitrary simultaneous integer spectator equations. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

open Model
variable {M N : Model} {x : M.obj n} {z : M.A} {r : ℕ}

open FiniteSlot
variable {I J : Type} {A : Action M} {Q : Equations A J} {H : J → AddSubgroup (FreeAbelianGroup I)}

namespace Operator
variable (T : Operator r)

lemma kernel (S : Test A) (h : z ∈ S.ker n) : T.act M z ∈ S.ker (n+r) := by
  rw [S.ker_iff] at h ⊢
  exact ⟨T.grade h.1,by rw [T.natural_map,h.2,map_zero]⟩

lemma source (S : Test A) (h : z ∈ S.source.fit n) :
    T.act M z ∈ S.source.fit (n+r) := by
  rw [S.source_span] at h
  apply map_of_span _ h
  rintro _ ⟨u,e,rfl⟩
  apply T.reduced
  intro v
  apply S.source_red
  have g := S.pull e v
  rwa [M.base_pull] at g

lemma support {y : Col I M} (a : y ∈ Q.fit H n) : (T.act M).comp y ∈ Q.fit H (n+r) := by
  rw [Q.mem] at a ⊢
  exact ⟨fun i => T.kernel _ (a.1 i),fun j w e => T.kernel _ (a.2 j w e)⟩

end Operator

def selected (Q : Equations A J) (n : ℕ) :=
  Q.compact.ker n ⊓ ⨅ j, (Q.sheet j).ker n

lemma mem_selected (Q : Equations A J) : z ∈ selected Q n ↔
    z ∈ Q.compact.ker n ∧ ∀ j, z ∈ (Q.sheet j).ker n :=
  ⟨fun e => ⟨e.1,AddSubgroup.mem_iInf.mp e.2⟩,fun e => ⟨e.1,AddSubgroup.mem_iInf.mpr e.2⟩⟩

lemma selected_d (a : z ∈ selected Q (n+1)) : M.d z ∈ selected Q n := by
  rw [mem_selected] at a ⊢
  exact ⟨Q.compact.ker_d a.1,fun j => (Q.sheet j).ker_d (a.2 j)⟩

lemma Operator.selected (T : Operator r) (e : z ∈ Vertical.selected Q n) :
    T.act M z ∈ Vertical.selected Q (n+r) := by
  rw [mem_selected] at e ⊢
  exact ⟨T.kernel _ e.1,fun j => T.kernel _ (e.2 j)⟩

def domain (Q : Equations A J) : Assembly.Domain M.complex where
  fit := selected Q
  small _ _ e := Q.compact.ker_grade e.1
  down _ _ := selected_d

def normalized (Q : Equations A J) : Assembly.Domain M.complex where
  fit k := selected Q k ⊓ (project M - AddMonoidHom.id M.A).ker
  small _ _ e := Q.compact.ker_grade e.1.1
  down _ x e := by
    have g : project M x = x := sub_eq_zero.mp e.2
    exact ⟨selected_d e.1,AddMonoidHom.mem_ker.mpr (by
      change project M (M.d x) - M.d x=0
      rw [←commute,g,sub_self])⟩

lemma normalized_iff : z ∈ (normalized Q).fit n ↔ z∈selected Q n ∧ project M z=z :=
  ⟨fun h => ⟨h.1,sub_eq_zero.mp h.2⟩,fun h => ⟨h.1,sub_eq_zero.mpr h.2⟩⟩

end HaefligerThurston.Vertical
