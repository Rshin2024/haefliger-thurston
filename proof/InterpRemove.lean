import InterpConditions
import Mathlib.Tactic.Abel

/-! Each of the three parameter specializations preserves the two
finite-dimensional hypotheses, including the same choice of words. -/
noncomputable section
namespace HaefligerThurston.Interpolation
variable {k A Γ J W : Type} [Field k] [Ring A] [Algebra k A] [Fintype W] {L : ℕ}
    [DecidableEq J]

def withMoved (j : J) (o : Option (Option (Other j))) (s : Finset (Other j)) :=
  let old := s.image Subtype.val
  match o with
  | some (some i) => if i ∈ s then insert j old else old
  | _ => old

lemma no_removed (j : J) (s : Finset (Other j)) : j ∉ s.image Subtype.val := by
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  exact i.property e

lemma block_remove (g : Γ → Option J → A) (j : J) (o : Option (Option (Other j)))
    (s : Finset (Other j)) : block (remove g j o) s = block g (withMoved j o s) := by
  funext x
  have old : (∑ i ∈ s.image Subtype.val, g x (some i)) = ∑ i ∈ s, g x (some i.val) :=
    Finset.sum_image Subtype.val_injective.injOn
  rcases o with _|(_|i)
  · simp [block,remove,withMoved,old]
  · simp [block,remove,withMoved,old]
  · by_cases hi : i ∈ s
    · simp [block,remove,withMoved,Finset.sum_add_distrib,hi, Finset.sum_insert (no_removed j s),
         old,add_comm]
    · simp [block,remove,withMoved,Finset.sum_add_distrib,hi,old]

lemma block_remove_anchor (g : Γ → Option J → A) (j : J) (o : Option (Option (Other j)))
    (s : Finset (Other j)) :
    ∃ t : Finset J, ∀ x, remove g j o x none + block (remove g j o) s x =
      g x none + block g t x := by
  rw [block_remove]
  by_cases h : o = some none
  · subst o
    refine ⟨insert j (s.image Subtype.val),fun x => ?_⟩
    simp [remove,withMoved,block,Finset.sum_insert (no_removed j s),add_assoc]
  · exact ⟨withMoved j o s,fun x => by simp [remove,h]⟩

theorem Static.restrict {g : Γ → Option J → A} {χ : Γ → k}
    {c : W → k} {w : W → Fin L → Γ} (h : Static g χ c w)
    (j : J) (o : Option (Option (Other j))) :
    Static (remove g j o) χ c w := by
  constructor
  · intro u v hne x y
    have ha (t : Option (Other j)) : t.map Subtype.val ≠ some j := by
      cases t with
      | none => simp
      | some i => simp [i.property]
    unfold remove
    apply Commute.add_left <;> apply Commute.add_right
    · apply h.commute _ _ (fun e => hne (Option.map_injective Subtype.val_injective e))
    · split
      · exact h.commute _ _ (ha u) x y
      · exact Commute.zero_right _
    · split
      · exact h.commute _ _ (Ne.symm (ha v)) x y
      · exact Commute.zero_left _
    · split
      next e =>
        rw [ite_eq_right (show o ≠ some v from fun e' => hne (Option.some.inj (e.symm.trans e')))]
        exact Commute.zero_right _
      next => exact Commute.zero_left _
  · intro s T ht
    obtain ⟨t,eq⟩ := block_remove_anchor g j o s
    exact h.anchor t T (fun x => by rw [←eq];exact ht x)
  · intro s x
    rw [block_remove]
    exact h.image _ x

end HaefligerThurston.Interpolation
