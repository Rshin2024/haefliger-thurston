import FiniteDirect.Order
import FiniteDirect.BoxSlab
import FiniteDirect.BoxSplit

/-! Cutting the list of marked levels at one of its interior levels. -/
noncomputable section
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

namespace Slab
variable (D : Slab n) {a b t : ℝ} {L H : Prop} {C : Finset ℝ} {x : E n}

def lower (t : ℝ) (C : Finset ℝ) := C.filter (· < t)
def upper (t : ℝ) (C : Finset ℝ) := C.filter (t < ·)

lemma in_lower {s : ℝ} : s ∈ lower t C ↔ s ∈ C ∧ s < t := Finset.mem_filter
lemma in_upper {s : ℝ} : s ∈ upper t C ↔ s ∈ C ∧ t < s := Finset.mem_filter

lemma part_left (L H : Prop) (ht : t ∈ C) (htb : t < b) :
    Sub (D.region a t L True (lower t C)) (D.region a b L H C) := by
  have e : D.body a t ⊆ D.body a b :=
    fun _ hx => ⟨hx.1,hx.2.1,le_trans hx.2.2 htb.le⟩
  refine ⟨e,?_⟩
  intro x h
  refine ⟨e h.1,?_⟩
  rcases h.2 with hs|hl|⟨_,hh⟩|hc
  · exact Or.inl hs
  · exact Or.inr (.inl hl)
  · exact Or.inr (.inr (.inr (hh.symm ▸ ht)))
  · exact Or.inr (.inr (.inr (in_lower.mp hc).1))

lemma part_right (L H : Prop) (ht : t ∈ C) (hat : a < t) :
    Sub (D.region t b True H (upper t C)) (D.region a b L H C) := by
  have e : D.body t b ⊆ D.body a b :=
    fun _ hx => ⟨hx.1,le_trans hat.le hx.2.1,hx.2.2⟩
  refine ⟨e,?_⟩
  intro x h
  refine ⟨e h.1,?_⟩
  rcases h.2 with hs|⟨_,hl⟩|hh|hc
  · exact Or.inl hs
  · exact Or.inr (.inr (.inr (hl.symm ▸ ht)))
  · exact Or.inr (.inr (.inl hh))
  · exact Or.inr (.inr (.inr (in_upper.mp hc).1))

lemma part_bdy (L H : Prop) (hat : a < t) (htb : t < b)
    (hx : x ∈ (D.region a b L H C).B) :
    x ∈ (D.region a t L True (lower t C)).B ∨
    x ∈ (D.region t b True H (upper t C)).B := by
  rcases lt_trichotomy (x D.r) t with hl|he|hh
  · left
    refine ⟨⟨hx.1.1,hx.1.2.1,hl.le⟩,?_⟩
    rcases hx.2 with e|e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    · exact False.elim ((hl.trans htb).ne e.2)
    · exact .inr (.inr (.inr (in_lower.mpr ⟨e,hl⟩)))
  · exact .inl ⟨⟨hx.1.1,hx.1.2.1,he.le⟩,.inr (.inr (.inl ⟨trivial,he⟩))⟩
  · right
    refine ⟨⟨hx.1.1,hh.le,hx.1.2.2⟩,?_⟩
    rcases hx.2 with e|e|e|e
    · exact .inl e
    · exact False.elim ((hat.trans hh).ne e.2.symm)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (in_upper.mpr ⟨e,hh⟩)))

lemma divide (L H : Prop) (ht : t ∈ C) (hat : a < t) (htb : t < b) :
    Divides (D.region a b L H C) (D.region a t L True (lower t C))
      (D.region t b True H (upper t C)) D.r t := by
  refine ⟨D.part_left L H ht htb,D.part_right L H ht hat,?_,
    fun _ hx => D.part_bdy L H hat htb hx,fun _ h => h.2.2,fun _ h => h.2.1,?_,
    fun _ h => h.1,fun _ h => h.1⟩
  · intro x hx
    rcases le_total (x D.r) t with hl|hh
    · exact .inl ⟨hx.1,hx.2.1,hl⟩
    · exact .inr ⟨hx.1,hh,hx.2.2⟩
  · intro x hx he
    exact ⟨⟨⟨hx.1,hx.2.1,he.le⟩,.inr (.inr (.inl ⟨trivial,he⟩))⟩,
      ⟨⟨hx.1,he.ge,hx.2.2⟩,.inr (.inl ⟨trivial,he⟩)⟩⟩

end Slab

end FiniteTransport.Box
