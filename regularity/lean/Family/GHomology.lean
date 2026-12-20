import Family.GRead
import Family.GSmall
import Family.GTorus

/-! # Nonbounding even-dimensional tori in two integral simplicial homology models

The hypothesis is the discrete bar obstruction from the small commuting pair.
The cycles are the same two affine triangles in the joint and continuous models.
-/
noncomputable section
namespace HTFamily.G
open CategoryTheory.Limits FiniteOrderTools Strip
variable {d : ℕ} [NeZero d]

/-- A joint torus which also fails to bound after forgetting parameter derivatives. -/
theorem nonbounding (h : M.Conclusion d) :
    ∃ z : (joint d).Ch 2, (joint d).d 1 z = 0 ∧
      ∀ w : (plots d).Ch 3, (plots d).d 2 w ≠ (toPlots d).push 2 z := by
  obtain ⟨δ,hδ,create⟩ := can_realize d
  obtain ⟨f,g,hf,hg,hc,hfg⟩ := h δ hδ
  obtain ⟨t,ht⟩ := create f g hf hg
  obtain ⟨u,hu⟩ := create g f hg hf
  refine ⟨(joint d).gen t - (joint d).gen u, torus_cycle ht hu (commuting hc), ?_⟩
  intro w e
  exact hfg (read_bounds w ((congrArg (readLin d) e).trans (read_torus ht hu)))

/-- The same two triangles detect all positive multiples under the stronger bar hypothesis. -/
theorem infinite_cycle (h : M.Strong d) :
    ∃ z : (joint d).Ch 2, (joint d).d 1 z = 0 ∧ ∀ m : ℕ, 0 < m →
      ∀ w : (plots d).Ch 3, (plots d).d 2 w ≠ (m:ℤ) • (toPlots d).push 2 z := by
  obtain ⟨δ,hδ,create⟩ := can_realize d
  obtain ⟨f,g,hf,hg,hc,hfg⟩ := h δ hδ
  obtain ⟨t,ht⟩ := create f g hf hg
  obtain ⟨u,hu⟩ := create g f hg hf
  refine ⟨(joint d).gen t - (joint d).gen u, torus_cycle ht hu (commuting hc), ?_⟩
  intro m hm w e
  apply hfg
  apply read_torsion w hm
  rw [e, map_zsmul]
  exact congrArg (fun x => (m:ℤ) • x) (read_torus ht hu)

/-- Actual Mathlib simplicial homology of continuous spatial C^(d+1) plots,
normalized by constant right composition. -/
theorem plots_nonzero (h : M.Conclusion d) :
    ¬ IsZero ((Critical.Component.source (E d) (d+1)).homology (ModuleCat.of ℤ ℤ) 2) := by
  intro he
  obtain ⟨z,hz,hn⟩ := nonbounding h
  have hc : (plots d).d 1 ((toPlots d).push 2 z) = 0 := by
    rw [(toPlots d).d_push, hz, map_zero]
  obtain ⟨w,hw⟩ := ((plots d).exact_iff 1).mp he _ hc
  exact hn w hw

/-- Actual Mathlib simplicial homology of jointly C^(d+1) compact transports. -/
theorem joint_nonzero (h : M.Conclusion d) :
    ¬ IsZero ((@FiniteTransport.simplicial (reg d) (2*d)).homology (ModuleCat.of ℤ ℤ) 2) := by
  intro he
  obtain ⟨z,hz,hn⟩ := nonbounding h
  obtain ⟨w,hw⟩ := ((joint d).exact_iff 1).mp he _ hz
  apply hn ((toPlots d).push 3 w)
  rw [(toPlots d).d_push, hw]

end HTFamily.G
