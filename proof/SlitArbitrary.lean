import SlitJoin

/-!
# An arbitrary family of strips with common central ball

All finite collections of labels are handled inside one larger
resolved shape, by the directedness under union. No common finite
list of permitted directions is required on the whole group.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Shape
open Rapid Set Filter Real Tail Tail.Bar Placement.Linear
open ThinArray.Internal.Comparison (Trivial)

variable {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} {p : ℕ} {U V : Shape I E}

lemma Resolved.meet (h : U.Resolved a p) (V : Shape I E) : (U.meet V).Resolved a p := by
  intro W
  have e := h (V.meet W)
  rwa [mark_meet,mark_meet,inf_assoc,← mark_meet,← mark_meet]

def combined (a : Weight I) (B : J → Shape I E) := ⨆ j, (B j).mark a

instance combined_normal (a : Weight I) (B : J → Shape I E) : (combined a B).Normal := by
  unfold combined
  infer_instance

def Stages (a : Weight I) (B : J → Shape I E) (p : ℕ) :=
  {U : Shape I E // U.Resolved a p ∧ U.mark a ≤ combined a B}

def stage {B : J → Shape I E} (s : Stages a B p) := s.val.mark a

variable {B : J → Shape I E}

lemma directed (hp : 0 < p) : Directed (· ≤ ·) (stage (a:=a) (B:=B) (p:=p)) := by
  intro s t
  have e := s.val.mark_join t.val a
  refine ⟨⟨s.val.join t.val,s.property.1.join t.property.1 hp,?_⟩,?_,?_⟩
  · rw [e]
    exact sup_le s.property.2 t.property.2
  · exact (show s.val.mark a ≤ s.val.mark a ⊔ t.val.mark a from le_sup_left).trans_eq e.symm
  exact (show t.val.mark a ≤ s.val.mark a ⊔ t.val.mark a from le_sup_right).trans_eq e.symm

def single (h : ∀ j, (B j).Resolved a p) (j : J) : Stages a B p :=
  ⟨B j,h j,le_iSup (fun k => (B k).mark a) j⟩

lemma union_stages (h : ∀ j, (B j).Resolved a p) :
    ⨆ s : Stages a B p, stage s = combined a B := by
  apply le_antisymm
  · exact iSup_le (fun s => s.property.2)
  exact iSup_le (fun j => le_iSup (stage (a:=a) (B:=B) (p:=p)) (single h j))

variable [Nonempty J]

theorem resolution (hp : 0 < p) (h : ∀ j, (B j).Resolved a p) :
    Resolution ((ball I E).mark a) (combined a B) p := by
  have : Nonempty (Stages a B p) := ⟨single h (Classical.arbitrary J)⟩
  rw [← union_stages h]
  exact Resolution.directed (directed hp) (fun s => s.property.1.self)

theorem cutoff (hp : 0 < p) (h : ∀ j, (B j).Resolved a p) :
    Discrete.Cutoff (combined a B) := by
  have : Nonempty (Stages a B p) := ⟨single h (Classical.arbitrary J)⟩
  rw [← union_stages h]
  exact cutoff_directed (directed hp) (fun s => (s.val.cuttable a).cutoff)

omit [FiniteDimensional ℝ E] [Nonempty J] in
lemma mark_le (B : J → Shape I E) (j : J) (a : Weight I) : (B j).mark a ≤ combined a B :=
  le_iSup (fun k => (B k).mark a) j

theorem into_union (hp : 0 < p) (h : ∀ j, (B j).Resolved a p) (j : J) :
    Function.Bijective (rmap (Subgroup.inclusion (mark_le B j a)) p) :=
  (h j).self.map_larger (resolution hp h) _

theorem comparison (hp : 0 < p) (h : ∀ j, (B j).Resolved a p) {n : ℕ} (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (combined a B) n) :=
  Discrete.inclusion_bijective _ hp ((vanishes_iff _ _).mp (resolution hp h).lower) (cutoff hp h) hn

end HaefligerThurston.ThinArray.Slit.Shape
