import FullSlotReadingPairs
import FourierGraphColorList

/-!
# Signed occurrences with fixed common arity

Before a finite splitting, an arbitrary integral chain with a uniform
width bound and zero observed augmentation can be written as equally
many positive and negative entries. Padding costs no extra width in
either list. Repeated entries are retained.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Occurrences
open Refinement.Tuples FreeAbelianGroup

variable {X Y Z : Type} {m n : ℕ} {z : FreeAbelianGroup Y} (f : X → Y)

def centered (b : Y) : FreeAbelianGroup Y →+ FreeAbelianGroup Y :=
  lift (fun y => of y - of b)

def pair (x y : Fin m → X) := ∑ i, (of (f (x i)) - of (f (y i)))

lemma append (x y : Fin m → X) (u v : Fin n → X) :
    pair f (Fin.append x u) (Fin.append y v) = pair f x y + pair f u v := by
  unfold pair
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

lemma padded (x y : Fin m → X) (b : X) (h : m ≤ n) :
    ∃ u v : Fin n → X, pair f u v = pair f x y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Fin.append x (fun _ : Fin r => b),Fin.append y (fun _ : Fin r => b),?_⟩
  rw [append]
  simp [pair]

lemma represent (b : X) (h : Terms (fun a => ∃ x, a = of (f x)) m z) :
    ∃ x y : Fin m → X, pair f x y = centered (f b) z := by
  induction h with
  | zero => exact ⟨Fin.elim0,Fin.elim0,by simp [pair]⟩
  | single h =>
    obtain ⟨x,rfl⟩ := h
    refine ⟨fun _ => x,fun _ => b,?_⟩
    rw [centered,lift_apply_of]
    simp [pair]
  | neg _ ih =>
    obtain ⟨x,y,e⟩ := ih
    refine ⟨y,x,?_⟩
    rw [map_neg,← e]
    simp [pair,Finset.sum_sub_distrib]
  | add _ _ ih ik =>
    obtain ⟨x,y,e⟩ := ih
    obtain ⟨u,v,h⟩ := ik
    exact ⟨_,_,(append f x y u v).trans (by rw [e,h,map_add])⟩
  | enlarge _ h ih =>
    obtain ⟨x,y,e⟩ := ih
    exact e ▸ padded f x y b h

lemma map_gen (q : Y → Z) (x : Y) : FreeAbelianGroup.map q (of x) = of (q x) :=
  FreeAbelianGroup.map_of _ _

lemma centered_eq (b : Y) (q : Y → Z) (h : FreeAbelianGroup.map q z = 0) : centered b z = z := by
  have e : centered b z = z - lift (fun _ : Z => of b) (FreeAbelianGroup.map q z) := by
    clear h
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih];abel
    | add _ _ ih ik => simp only [map_add,ih,ik];abel
    | of x =>
      rw [centered,lift_apply_of,map_gen,lift_apply_of]
  rwa [h,map_zero,sub_zero] at e

lemma signed (b : X) (h : Terms (fun a => ∃ x, a = of (f x)) m z)
    (q : Y → Z) (he : FreeAbelianGroup.map q z = 0) :
    ∃ x y : Fin m → X, pair f x y = z := by
  obtain ⟨x,y,e⟩ := represent f b h
  exact ⟨x,y,e.trans (centered_eq _ q he)⟩

lemma equal_sums {x y : Fin m → X} (e : pair f x y = z)
    (q : Y → Z) (h : FreeAbelianGroup.map q z = 0) :
    ∑ i, of (q (f (x i))) = ∑ i, of (q (f (y i))) := by
  apply sub_eq_zero.mp
  rw [← e,pair,map_sum] at h
  simp only [map_sub,map_gen,Finset.sum_sub_distrib] at h
  exact h

end HaefligerThurston.FiniteSlot.Occurrences
