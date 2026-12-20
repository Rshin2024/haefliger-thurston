import FiniteDirect.Order
import FiniteDirect.ReadCutJoin
import FiniteDirect.FrameRealize

/-!
# Framed points are unchanged by inserting any number of zero vertices
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S)
variable {k l m n : ℕ}

def restrict (f : IX k → IX l) (a : FramedString n l) : FramedString n k where
  str := restrictΓ (Model n) f a.str
  M i := a.M (f i)
  frame _ _ := a.frame _ _

omit [FiniteDirect.Regularity] in
lemma missing_zero {f : IX k → IX l} (hf : StrictMono f) {t : S k} {v : S l}
    (e : ∀ i, v.val (f i) = t.val i) {p : IX l} (hp : ∀ i, f i ≠ p) :
    v.val p = 0 := by
  have hh : p ∉ Finset.univ.image f := by
    intro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    exact hp j he
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert p (Finset.univ.image f)))
    (f := v.val) (fun i _ _ => v.property.1 i)
  rw [Finset.sum_insert hh,Finset.sum_image hf.injective.injOn,v.property.2] at h
  simp only [e,t.property.2] at h
  exact le_antisymm (by linarith) (v.property.1 p)

/-- Restricting to an ordered sublist that still carries the total
weight gives the same point, including the path in the linear realization. -/
lemma point_restrict {f : IX k → IX l} (hf : StrictMono f) {t : S k} {v : S l}
    (e : ∀ i, v.val (f i) = t.val i) (a : FramedString n l) :
    a.point v = (restrict f a).point t := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
  have hkl : k ≤ l := by
    have h := Fintype.card_le_of_injective f hf.injective
    simp [IX] at h
    exact h
  by_cases b : k = l
  · subst l
    obtain rfl := hf.eq_id
    have he : v = t := Subtype.ext (funext e)
    subst v
    rfl
  cases l with
  | zero => omega
  | succ l =>
    have nc : ¬ Function.Surjective f := by
      intro h
      have hl := Fintype.card_le_of_surjective f h
      simp [IX] at hl
      omega
    unfold Function.Surjective at nc
    push Not at nc
    obtain ⟨p,hp⟩ := nc
    obtain ⟨w,rfl⟩ := Hur.insert_of_zero p v (missing_zero hf e hp)
    choose g hg using fun i => Fin.exists_succAbove_eq (hp i)
    have ho : StrictMono g := fun i j h =>
      Fin.succAbove_lt_succAbove_iff (p := p) |>.mp (by rw [hg,hg]; exact hf h)
    have hw (i : IX k) : w.val (g i) = t.val i := by
      rw [← Hur.insert_other p, hg, e]
    have he : restrict g (a.drop p) = restrict f a := by
      have hfg : (p.succAbove ∘ g) = f := funext hg
      change restrict (p.succAbove ∘ g) a = _
      rw [hfg]
    have step := ih l (Nat.lt_succ_self l) ho hw (a.drop p)
    rw [FramedString.point_face,step,he]

lemma point_head (a : FramedString n (dim k m)) (t : S k) (w : S m) :
    a.point (join 0 t w) = (restrict (head m) a).point t :=
  point_restrict (head_mono k m) (fun i => by simp) a

lemma point_tail (a : FramedString n (dim k m)) (t : S k) (w : S m) :
    a.point (join 1 t w) = (restrict (tail k) a).point w :=
  point_restrict (tail_mono k m) (fun i => by simp) a

lemma point_extend (p : IX (k+1)) (a : FramedString n (dim (k+1) m))
    (u : I) (t : S k) (w : S m) :
    a.point (join u (Hur.insert p t) w) =
      (restrict (extend m p.succAbove) a).point (join u t w) := by
  refine point_restrict (extend_mono (Fin.strictMono_succAbove p) m) ?_ a
  intro i
  refine split (k:=k) (m:=m) i ?_ ?_
  · intro j
    simp
  · intro j
    simp

end FiniteOrderTools.FiniteGerms.ReadCut
