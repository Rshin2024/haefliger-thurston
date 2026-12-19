import PlusGermActions
import PlusGermPairs
import ReadCutOrder

/-!
# Ordered restrictions of a weighted nerve

We need arbitrary vertex maps to repeat adjacent slots, and ordered
injections to remove the slots of weight zero.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open Hur (S insert insert_of_zero insert_other)
variable {n j k m : ℕ} {L : System n}

structure Indexed (L : System n) where
  pull : ∀ {j k : ℕ}, (IX j → IX k) → C(L.D.obj k,L.D.obj j)
  identity : ∀ k (a : L.D.obj k), pull id a = a
  composite : ∀ {j k m} (u : IX k → IX m) (v : IX j → IX k) (a : L.D.obj m),
    pull v (pull u a) = pull (u ∘ v) a
  face : ∀ k i a, pull (Fin.succAbove i) a = L.D.face k i a
  action : ∀ {j k} (u : IX j → IX k) A a, pull u (L.act k A a) = L.act j (A ∘ u) (pull u a)

def germIndices (n : ℕ) : Indexed (germSystem n) where
  pull u := restrictΓ (Model n) u
  identity _ _ := rfl
  composite _ _ _ := rfl
  face _ _ _ := rfl
  action _ _ _ := rfl

def linearIndices (n : ℕ) : Indexed (linearSystem n) where
  pull u := restrictG (G n) u
  identity _ _ := rfl
  composite _ _ _ := rfl
  face _ _ _ := rfl
  action _ _ _ := rfl

namespace Indexed
variable (R : Indexed L)

lemma sublist {f : IX k → IX m} (hf : StrictMono f) {t : S k} {w : S m}
    (e : ∀ i, w.val (f i) = t.val i) (a : L.D.obj m) :
    L.D.cell w a = L.D.cell t (R.pull f a) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hkm : k ≤ m := by
      have h := Fintype.card_le_of_injective f hf.injective
      simpa [IX] using h
    by_cases b : k = m
    · subst m
      obtain rfl := hf.eq_id
      have he : w = t := Subtype.ext (funext e)
      rw [he,R.identity]
    cases m with
    | zero => omega
    | succ m =>
      have nc : ¬ Function.Surjective f := by
        intro h
        have hl := Fintype.card_le_of_surjective f h
        simp [IX] at hl
        omega
      unfold Function.Surjective at nc
      push Not at nc
      obtain ⟨p,hp⟩ := nc
      obtain ⟨v,rfl⟩ := insert_of_zero p w (ReadCut.missing_zero hf e hp)
      choose g hg using fun i => Fin.exists_succAbove_eq (hp i)
      have ho : StrictMono g := fun i j h =>
        Fin.succAbove_lt_succAbove_iff (p := p) |>.mp (by rw [hg,hg]; exact hf h)
      have hv (i : IX k) : v.val (g i) = t.val i := by
        rw [← insert_other p,hg,e]
      have hfg : (p.succAbove ∘ g) = f := funext hg
      rw [Diagram.cell_glue,← R.face,ih m (Nat.lt_succ_self m) ho hv,R.composite,hfg]

end Indexed
end HaefligerThurston.Geometric.Plus
