import Peak.ACoeffCore

/-! Recover the coefficient of a detected witness from the mass and raw probe limits. -/
noncomputable section
namespace Peak.A
open Filter
open scoped Topology Classical

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
  {f : Fin d.p → Maps d} {A : ι → Maps d} {e : ι}
  {m C : ℝ} {P : Packet d ι L}

private theorem witness_dot (h : TestOK f A e m C P) (l : L) (hm : Tendsto (P.μ l) uf (𝓝 (mass P l))) (i j : Fin d.p) :
    tdot (P.V j) (P.U i l e) = if i = j then mass P l else 0 := by
  have hμ : Tendsto (fun n => if i = j then P.μ l n else 0) uf
      (𝓝 (if i = j then mass P l else 0)) := by
    by_cases h' : i = j
    · simp only [ite_eq_left h']
      exact hm
    · simp only [ite_eq_right h']
      exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((tdot_lim (h.witness j).1 (h.regular i l e)).sub hμ)
    ((h.hit j i l).mono_left Nat.hyperfilter_le_atTop))

theorem coeff_hit_of_witness (h : TestOK f A e m C P) (hf : ∀ j, uniformD (f j))
    {l : L} (hl : 0 < mass P l) (i j : Fin d.p) (a : ι)
    (hm : Tendsto (P.μ l) uf (𝓝 (mass P l)))
    (hc : ∀ b, tdot (forms (f j)) (P.U i l b) = tdot (P.V j) (P.U i l b)) :
    coeff P l (f j) i a = if i = j ∧ P.rep l a = P.rep l e then 1 else 0 := by
  by_cases he : P.rep l a = P.rep l e
  · rw [coeff_tie h l (hf j) i he, coeff, hc e, witness_dot h l hm i j]
    by_cases eq : i = j
    · rw [ite_eq_left eq, ite_eq_left ⟨eq, he⟩, div_self hl.ne']
    · rw [ite_eq_right eq, ite_eq_right (fun hh => eq hh.1), zero_div]
  · have hz := tendsto_nhds_unique (tdot_lim (h.witness j).1 (h.regular i l a))
      ((h.miss j i l a he).mono_left Nat.hyperfilter_le_atTop)
    rw [coeff, hc a, hz, zero_div, ite_eq_right (fun hh => he hh.2)]

end Peak.A
