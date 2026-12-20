import Peak.ACoeff
import Peak.AOrbitDefs

/-! On a finite list, the increment at an actor equals the corresponding
normalized probe pairing. Distinct increments must use distinct representatives. -/
noncomputable section
namespace Peak.A
open scoped Classical

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
    {f : Fin d.p → Maps d} {F : Fin d.p → El d} {A : ι → El d} {e : ι}
    {m C : ℝ} {P : Packet d ι L} {l : L}

def packetAlpha (P : Packet d ι L) (l : L) (e : ι) : Alpha d :=
  fun g i => coeff P l g.val i e

theorem packet_inc (h : TestOK f (fun a => (A a).val) e m C P)
    (l : L) (g : El d) (a : ι) (i : Fin d.p) :
    inc (packetAlpha P l e) g (A a) i = coeff P l g.val i a :=
  coeff_rule h (fun j => (A j).property) l g.property i a

theorem packet_same (h : TestOK f (fun a => (A a).val) e m C P)
    {a b : ι} (ht : P.rep l a = P.rep l b) :
    Same (packetAlpha P l e) (A a) (A b) := by
  intro g i
  rw [packet_inc h, packet_inc h, coeff_tie h l g.property i ht]

theorem packet_energy (h : TestOK f (fun a => (A a).val) e m C P)
    (l : L) (g : El d) (i : Fin d.p) (s : Finset (El d))
    (hs : (↑s : Set (El d)) ⊆ Set.range A)
    (hp : Set.Pairwise (↑s : Set (El d)) (fun a b => ¬ Same (packetAlpha P l e) a b)) :
    ∑ a ∈ s, |inc (packetAlpha P l e) g a i| ^ d.p ≤
      ∑ a, if P.rep l a = a then |coeff P l g.val i a| ^ d.p else 0 := by
  have ex (a : El d) : ∃ j : ι, a ∈ s → A j = a := by
    by_cases ha : a ∈ s
    · obtain ⟨j,hj⟩ := hs ha
      exact ⟨j, fun _ => hj⟩
    exact ⟨e, fun h' => absurd h' ha⟩
  choose k hk using ex
  let r : El d → ι := fun a => P.rep l (k a)
  let y : ι → ℝ := fun a =>
    if P.rep l a = a then |coeff P l g.val i a| ^ d.p else 0
  have hi : Set.InjOn r (↑s : Set (El d)) := by
    intro a ha b hb he
    by_contra hn
    apply hp ha hb hn
    have hs' := packet_same h (l := l) (a := k a) (b := k b) he
    rwa [hk a ha, hk b hb] at hs'
  have hc (a : El d) (ha : a ∈ s) :
      inc (packetAlpha P l e) g a i = coeff P l g.val i (r a) := by
    have h₁ := packet_inc h l g (k a) i
    rw [hk a ha] at h₁
    exact h₁.trans (coeff_tie h l g.property i (h.idem l (k a)).symm)
  trans ∑ j ∈ s.image r, y j
  · rw [Finset.sum_image hi]
    apply Finset.sum_le_sum
    intro a ha
    have hr : P.rep l (r a) = r a := h.idem l (k a)
    rw [hc a ha]
    simp only [y, hr, ite_true, le_refl]
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    unfold y
    split
    · exact pow_nonneg (abs_nonneg _) _
    · exact le_rfl

theorem packet_hit (h : TestOK f (fun a => (A a).val) e m C P)
    (hf : ∀ j, uniformD (f j)) (hflat : ∀ j, flat (forms (F j).val - forms (f j)))
    (hl : 0 < mass P l) (i j : Fin d.p) (a : ι) :
    inc (packetAlpha P l e) (F j) (A a) i =
      if i = j ∧ P.rep l a = P.rep l e then 1 else 0 := by
  rw [packet_inc h, coeff_same h l (F j).property (hf j) (hflat j), coeff_hit h hf hl]

end Peak.A
