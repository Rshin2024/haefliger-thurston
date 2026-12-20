import Family.MManyDefs
import Family.GBase
import Family.GSmall
import Family.GRead
import Family.GTorus
import Disproof.GMany

/-! Integral independence of the same torus family in both plot models. -/
noncomputable section
namespace HTFamily.G
open HTFamily.M HTFamily.Many FiniteOrderTools.Strip

variable {d : ℕ}

private lemma increase_ctrl {f : D d} {A B : ℝ} (h : ctrl A f) (e : A ≤ B) :
    ctrl B f := ⟨h.1.mono e e, h.2.mono e e⟩

private lemma finite_fills {α : Type} (a b p : α → D d)
    (h : ∀ i, (∃ C : ℝ, ctrl C (a i)) ∧ (∃ C : ℝ, ctrl C (b i)) ∧
      (∃ C : ℝ, ctrl C (p i)))
    (w : α →₀ ℤ) {z : Two d}
    (e : z =
      ∑ i ∈ w.support, w i • M.bd (a i) (b i) (p i)) :
    ∃ (k : ℕ) (v : Fin k → ℤ) (C : ℕ), Fills z k v C := by
  classical
  have point (i : α) : ∃ C : ℕ, ctrl C (a i) ∧ ctrl C (b i) ∧ ctrl C (p i) := by
    obtain ⟨⟨A,ha⟩,⟨B,hb⟩,⟨D',hd⟩⟩ := h i
    obtain ⟨C,hC⟩ := exists_nat_ge (max A (max B D'))
    obtain ⟨hA,hBD⟩ := max_le_iff.mp hC
    obtain ⟨hB,hD⟩ := max_le_iff.mp hBD
    exact ⟨C, increase_ctrl ha hA, increase_ctrl hb hB, increase_ctrl hd hD⟩
  choose c hc using point
  let t : Fin w.support.card → α := fun j => (w.support.equivFin.symm j).val
  refine ⟨w.support.card, fun j => w (t j), w.support.sup c,
    fun j => a (t j), fun j => b (t j), fun j => p (t j), ?_, ?_⟩
  · intro j
    have hj : t j ∈ w.support := (w.support.equivFin.symm j).property
    have hC : (c (t j) : ℝ) ≤ ((w.support.sup c : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup hj)
    obtain ⟨ha,hb,hd⟩ := hc (t j)
    exact ⟨increase_ctrl ha hC, increase_ctrl hb hC, increase_ctrl hd hC⟩
  · rw [e, ← Finset.sum_attach, Finset.attach_eq_univ, ← w.support.equivFin.symm.sum_comp]

variable [NeZero d]

/-- Every nonzero finite integral combination of distinct torus cycles remains
nonbounding in the continuous plot complex. -/
theorem many_tori (h : HTFamily.Many.IndependentFamily d) :
    ∃ z : Branch → (joint d).Ch 2, (∀ b, (joint d).d 1 (z b) = 0) ∧
      ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
        ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
          ∀ w : (plots d).Ch 3, (plots d).d 2 w ≠ ∑ j, a j • (toPlots d).push 2 (z (t j)) := by
  obtain ⟨δ, hδ, create⟩ := can_realize d
  obtain ⟨F, L, hsmall, hind⟩ := h δ hδ
  have realize (b : Branch) : ∃ z : (joint d).Ch 2, (joint d).d 1 z = 0 ∧
      (readLin d) ((toPlots d).push 2 z) = torus (F b) (L b) := by
    obtain ⟨hf, hg, hc⟩ := hsmall b
    obtain ⟨u, hu⟩ := create (F b) (L b) hf hg
    obtain ⟨v, hv⟩ := create (L b) (F b) hg hf
    exact ⟨(joint d).gen u - (joint d).gen v, torus_cycle hu hv (commuting hc),
      read_torus hu hv⟩
  choose z hz hread using realize
  refine ⟨z, hz, ?_⟩
  intro l t ht a i hi w he
  have hsum := congrArg (readLin d) he
  rw [map_sum] at hsum
  simp only [map_zsmul, hread] at hsum
  obtain ⟨k, v, C, hfill⟩ := finite_fills (α := P d 3)
    (fun p => ratio p 0 1) (fun p => ratio p 1 2) (fun p => ratio p 2 3)
    (fun p => ⟨ratio_ctrl p _ _, ratio_ctrl p _ _, ratio_ctrl p _ _⟩)
    w (hsum.symm.trans (read_sum w))
  exact hind l t ht a i hi k v C hfill

theorem plots_many_cycles (h : HTFamily.Many.IndependentFamily d) :
    HTNegative.Reverse.ManyCycles (plots d) 1 := by
  obtain ⟨z, hz, hn⟩ := many_tori h
  refine ⟨fun b => (toPlots d).push 2 (z b), ?_, hn⟩
  intro b
  rw [(toPlots d).d_push, hz, map_zero]

theorem joint_many_cycles (h : HTFamily.Many.IndependentFamily d) :
    HTNegative.Reverse.ManyCycles (joint d) 1 := by
  obtain ⟨z, hz, hn⟩ := many_tori h
  refine ⟨z, hz, ?_⟩
  intro l t ht a i hi w he
  apply hn l t ht a i hi ((toPlots d).push 3 w)
  rw [(toPlots d).d_push, he, map_sum]
  simp only [map_zsmul]

end HTFamily.G
