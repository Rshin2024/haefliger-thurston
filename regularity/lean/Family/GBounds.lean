import Family.MDefs

/-! Reindex a finite integral bar filling using its actual support. -/
noncomputable section
namespace HTFamily.G

variable {d : ℕ}

private lemma ctrl_weaken {f : D d} {A B : ℝ} (h : ctrl A f) (e : A ≤ B) :
    ctrl B f := ⟨h.1.mono e e, h.2.mono e e⟩

private lemma finite_shape {α : Type} (a b e : α → D d)
    (h : ∀ i, (∃ C : ℝ, ctrl C (a i)) ∧ (∃ C : ℝ, ctrl C (b i)) ∧
      (∃ C : ℝ, ctrl C (e i)))
    (w : α →₀ ℤ) {m : ℕ} {f g : D d}
    (eq : (m : ℤ) • M.torus f g =
      ∑ i ∈ w.support, w i • M.bd (a i) (b i) (e i)) :
    ∃ (k : ℕ) (v : Fin k → ℤ) (C : ℕ), M.Shape k v m C f g := by
  classical
  have point (i : α) : ∃ C : ℕ, ctrl C (a i) ∧ ctrl C (b i) ∧ ctrl C (e i) := by
    obtain ⟨⟨A,ha⟩,⟨B,hb⟩,⟨D',hd⟩⟩ := h i
    obtain ⟨C,hC⟩ := exists_nat_ge (max A (max B D'))
    obtain ⟨hA,hBD⟩ := max_le_iff.mp hC
    obtain ⟨hB,hD⟩ := max_le_iff.mp hBD
    exact ⟨C, ctrl_weaken ha hA, ctrl_weaken hb hB, ctrl_weaken hd hD⟩
  choose c hc using point
  let t : Fin w.support.card → α := fun j => (w.support.equivFin.symm j).val
  refine ⟨w.support.card, fun j => w (t j), w.support.sup c,
    fun j => a (t j), fun j => b (t j), fun j => e (t j), ?_, ?_⟩
  · intro j
    have hj : t j ∈ w.support := (w.support.equivFin.symm j).property
    have hC : (c (t j) : ℝ) ≤ ((w.support.sup c : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup hj)
    obtain ⟨ha,hb,hd⟩ := hc (t j)
    exact ⟨ctrl_weaken ha hC, ctrl_weaken hb hC, ctrl_weaken hd hC⟩
  · rw [eq, ← Finset.sum_attach, Finset.attach_eq_univ, ← w.support.equivFin.symm.sum_comp]

theorem finite_torsion {α : Type} (a b e : α → D d)
    (h : ∀ i, (∃ C : ℝ, ctrl C (a i)) ∧ (∃ C : ℝ, ctrl C (b i)) ∧
      (∃ C : ℝ, ctrl C (e i)))
    (w : α →₀ ℤ) {m : ℕ} (hm : 0 < m) {f g : D d}
    (eq : (m : ℤ) • M.torus f g =
      ∑ i ∈ w.support, w i • M.bd (a i) (b i) (e i)) : M.Torsion f g := by
  obtain ⟨k,v,C,hv⟩ := finite_shape a b e h w eq
  exact ⟨k,v,m,C,hm,hv⟩

theorem bounds_of_one {f g : D d} {k : ℕ} {w : Fin k → ℤ} {C : ℕ}
    (h : M.Shape k w 1 C f g) : M.Bounds f g := by
  obtain ⟨a,b,e,hc,eq⟩ := h
  exact ⟨k,C,a,b,e,w,hc,by simpa only [Nat.cast_one, one_smul] using eq⟩

theorem finite_bounds {α : Type} (a b e : α → D d)
    (h : ∀ i, (∃ C : ℝ, ctrl C (a i)) ∧ (∃ C : ℝ, ctrl C (b i)) ∧
      (∃ C : ℝ, ctrl C (e i)))
    (w : α →₀ ℤ) {f g : D d}
    (eq : M.torus f g = ∑ i ∈ w.support, w i • M.bd (a i) (b i) (e i)) :
    M.Bounds f g := by
  obtain ⟨k,v,C,hv⟩ := finite_shape a b e h w (m := 1) (f := f) (g := g)
    (by simpa only [Nat.cast_one, one_smul] using eq)
  exact bounds_of_one hv

end HTFamily.G
