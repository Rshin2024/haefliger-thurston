import Orbit.GBase
import Orbit.MDefs
import Orbit.GRead
import FiniteCritical.JetDistance

/-! Uniform support and derivative bounds for all letters of a finite bar filling. -/
noncomputable section
namespace HTOrbit.G
variable {d : Shape}

theorem has_ctrl (f : D d)
    (h : ∃ R : ℝ, Critical.Shift.Supported (Metric.closedBall (0 : E d) R) f)
    (hf : ContDiff ℝ (d.d+1 : ℕ) (f : E d → E d)) (hb : ContDiff ℝ (d.d+1 : ℕ) (f.symm : E d → E d)) :
    ∃ C : ℝ, ctrl C f := by
  obtain ⟨R, hs⟩ := h
  have forward := Critical.small_exact (r := d.d+1) (f := f) hs hf hb
  have backward := Critical.small_exact (r := d.d+1) (f := f⁻¹) hs.inv hb hf
  let C := max R (max (Critical.displacement (d.d+1) f) (Critical.displacement (d.d+1) f⁻¹))
  have hR : R ≤ C := le_max_left _ _
  have hF : Critical.displacement (d.d+1) f ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB : Critical.displacement (d.d+1) f⁻¹ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨C, forward.mono hR hF, backward.mono hR hB⟩

/-- The two endpoints and their inverses are compactly supported and C^(d.d+1). -/
theorem ratio_ctrl {k : ℕ} (p : P d k) (i j : Fin (k+1)) :
    ∃ C : ℝ, ctrl C (ratio p i j) := by
  obtain ⟨R,hR⟩ := p.regular.support
  apply has_ctrl
  · exact ⟨R,(hR (vert i)).mul (hR (vert j)).inv⟩
  · exact (p.regular.jets.regular (vert i)).comp (p.regular.back (vert j))
  · exact (p.regular.jets.regular (vert j)).comp (p.regular.back (vert i))

private lemma increase_ctrl {f : D d} {A B : ℝ} (h : ctrl A f) (e : A ≤ B) :
    ctrl B f := ⟨h.1.mono e e, h.2.mono e e⟩

/-- Enumerate the support and bound all letters of a finitely supported bar filling. -/
lemma finite_fills {α : Type} (a : α → Fin (d.p+1) → D d)
    (h : ∀ i j, ∃ C : ℝ, ctrl C (a i j))
    (w : α →₀ ℤ) {z : M.Bar (D d) d.p}
    (eq : z = ∑ i ∈ w.support, w i • M.bd (a i)) :
    ∃ k : ℕ, ∃ v : Fin k → ℤ, ∃ C : ℕ, M.Fills (d := d) z k v C := by
  classical
  have point (i : α) (j : Fin (d.p+1)) : ∃ C : ℕ, ctrl C (a i j) := by
    obtain ⟨A,ha⟩ := h i j
    obtain ⟨C,hC⟩ := exists_nat_ge A
    exact ⟨C, increase_ctrl ha hC⟩
  choose c hc using point
  let row (i : α) := Finset.univ.sup (c i)
  let t : Fin w.support.card → α := fun j => (w.support.equivFin.symm j).val
  refine ⟨w.support.card, fun j => w (t j), w.support.sup row, fun j => a (t j), ?_, ?_⟩
  · intro i j
    have hi : t i ∈ w.support := (w.support.equivFin.symm i).property
    have hrow : c (t i) j ≤ row (t i) := Finset.le_sup (Finset.mem_univ j)
    exact increase_ctrl (hc (t i) j) (Nat.cast_le.mpr (hrow.trans (Finset.le_sup hi)))
  · rw [eq, ← Finset.sum_attach, Finset.attach_eq_univ, ← w.support.equivFin.symm.sum_comp]

/-- Reading a finite plot boundary gives a single common integer bound
for all letters of a finite bar filling, even with empty support. -/
theorem bounds (w : (plots d).Ch (d.p+1)) {z : M.Bar (D d) d.p}
    (eq : readLin d d.p ((plots d).d d.p w) = z) :
    ∃ k : ℕ, ∃ a : Fin k → ℤ, ∃ C : ℕ, M.Fills (d := d) z k a C :=
  finite_fills (d := d) (α := P d (d.p+1)) consecutive
    (fun p j => ratio_ctrl p j.castSucc j.succ) w (eq.symm.trans (read_sum w))

end HTOrbit.G
