import BridgeConeBound
import BridgeSurviving

/-! Detect actual list representatives and the size of the contact graph. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
    {a b c u : G} {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}


lemma pure_slot : pure (R.slot S h τ k o n) := by
  rintro _ ⟨i,_,_,_,⟨_,_,l,_,_,rfl⟩,_,rfl⟩
  exact ⟨i,l,rfl⟩

lemma slot.read {t : Pin I G} (z : R.slot S h τ k o n (atomOf t)) :
    S.ok k t.1 ∧ ∃ U, R.Good k (τ t.1) o U ∧
      (∀ x ∈ t.2.val, x ∈ U) ∧ h t.1 + t.2.val.length = n+1 := by
  obtain ⟨i,_,m,e,⟨U,q,w,f,a,rfl⟩,u,v⟩ := z
  obtain ⟨b,c⟩ := recognized v
  rw [b,c]
  exact ⟨e,U,q,a,by omega⟩

def joint (S : Tags I) (V : Tags J) : Tags (I × J) where
  ok k t := S.ok k t.1 ∧ V.ok k t.2
  mono e a := ⟨S.mono e a.1,V.mono e a.2⟩

def mixed (η : J → Bool) (t : I × J) := η t.2

abbrev bulk (R : Scale G) (S : Tags I) (V : Tags J) (h : I → ℕ) (l : J → ℕ)
    (η : J → Bool) (k n : ℕ) :=
  R.batch (joint S V) (ht h l) (mixed η) k false n

lemma count (a : R.bulk S V h l η k n w) : (pack w).support.card ≤ R.price.w k :=
  support_width a pure_slot

lemma entry_good (a : R.bulk S V h l η k n w) (e : t ∈ (pack w).support) :
    R.slot (joint S V) (ht h l) (mixed η) k false n (atomOf t) := term_at pure_slot a e

lemma entry_actor (a : R.bulk S V h l η k n w) (e : t ∈ (pack w).support) :
    R.near k true (first t) (first t) := by
  obtain ⟨_,_,u,g,_⟩ := (entry_good a e).read
  exact u.actor (g _ (first_entry t))

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
