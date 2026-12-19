import HopfWords
import HopfMaps

/-!
# Free words with letters in exponential coordinates

The alphabet need not be a group. We pull the finite lists back along
the exponential-coordinate bijections and verify the same identity in
the free group on the Lie algebra.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Summation

variable {X Y B H : Type} [Group B] [Group H]

def substituted (l r m : X → Y) (s : Word X) : FreeGroup Y :=
  FreeGroup.map l (freeVal s) * FreeGroup.map r (freeVal s) * (FreeGroup.map m (freeVal s))⁻¹

lemma freeVal_map (f : X → Y) (s : Word X) :
    freeVal (onWord f s) = FreeGroup.map f (freeVal s) := by
  rw [freeVal,freeVal,← val_map]
  simp [onWord,Function.comp_def]

lemma exp_log_word (e : X ≃ B) (w : FreeGroup B) :
    FreeGroup.lift e (FreeGroup.map e.symm w) = FreeGroup.prod w := by
  rw [FreeGroup.lift_eq_prod_map,FreeGroup.map.comp]
  rw [show e ∘ e.symm = id from funext e.apply_symm_apply, FreeGroup.map.id]

lemma rename (e : X ≃ B) (f : Y ≃ H) {l : B →* H} {a : X → Y}
    (h : ∀ x, l (e x) = f (a x)) (s : Word B) :
    FreeGroup.map a (freeVal (onWord e.symm s)) =
      FreeGroup.map f.symm (FreeGroup.map l (freeVal s)) := by
  have he : a ∘ e.symm = f.symm ∘ l := by
    funext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp [h]
  rw [freeVal_map, FreeGroup.map.comp, FreeGroup.map.comp, he]

theorem coordinates (e : X ≃ B) (f : Y ≃ H)
    {l r m : B →* H} {a b c : X → Y}
    (hl : ∀ x, l (e x) = f (a x)) (hr : ∀ x, r (e x) = f (b x))
    (hm : ∀ x, m (e x) = f (c x)) {g : B}
    (h : ∃ (s : Word B) (t : Word (FreeGroup H)),
      FreeGroup.prod (freeVal s) = g ∧ defect l r m s = val t ∧
      ∀ p ∈ t, FreeGroup.prod p.2 = 1) :
    ∃ (s : Word X) (t : Word (FreeGroup Y)),
      FreeGroup.lift e (freeVal s) = g ∧ substituted a b c s = val t ∧
      ∀ p ∈ t, FreeGroup.lift f p.2 = 1 := by
  obtain ⟨s,t,hs,ht,hv⟩ := h
  refine ⟨onWord e.symm s, onWord (FreeGroup.map f.symm) t, ?_, ?_, ?_⟩
  · rw [freeVal_map, exp_log_word, hs]
  · rw [substituted, rename e f hl, rename e f hr, rename e f hm, val_map, ← ht, defect,
      map_mul, map_mul, map_inv]
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (exp_log_word f q.2).trans (hv q hq)

end HaefligerThurston.Hopf
