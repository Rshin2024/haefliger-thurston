import FiniteCritical.AverageRates

/-!
The same finite actor list works for every chosen sequence, regardless of
repetitions and order. Costing the ordered ratios uses the actual time mesh.
-/
noncomputable section
namespace Critical.Average
open FiniteOrderTools.Rapid Equiv Spectral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r m : ℕ} {A b ε : ℝ}

def entries (p : Distribution (E ≃ₜ E)) : List (Perm E) :=
  Finset.univ.toList.map fun i => (p.actor i).toEquiv⁻¹

def factor (p : Distribution (E ≃ₜ E)) (u : ℕ → Perm E) (t : ℕ × p.ι) :=
  conjugate (p.actor t.2) (u t.1)

omit [NormedSpace ℝ E] in
theorem entries_mem (p : Distribution (E ≃ₜ E)) (i : p.ι) : (p.actor i).toEquiv⁻¹ ∈ entries p :=
  List.mem_map.mpr ⟨i, by simp, rfl⟩

theorem entries_valid (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i)) :
    ∀ j ∈ entries p, Actor 4 j := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact (good_actor (hg i)).inv

theorem write_word (p : Distribution (E ≃ₜ E)) (u : ℕ → Perm E)
    (xs : List (ℕ × p.ι)) (hx : xs.length = m)
    (hu : ∀ j, Small r (3/8) (incrementScale r m A ε) (u j))
    (hv : ∀ t, Small r (1/2) (actorCost r * incrementScale r m A ε) (factor p u t))
    (hm : 0 < m) (hA : 1 ≤ A) (he : 0 ≤ ε) (hw : ratioCost r A * ε ≤ 1) :
    Word.Rep (Small r 4 (ratioCost r A * ε)) (entries p) (2*m)
      ((xs.map (fun t => u t.1)).prod * (xs.map (factor p u)).prod⁻¹) := by
  let a := incrementScale r m A ε
  let P := Small (E := E) r 4 (actorCost r * a)
  let g := fun t : ℕ × p.ι => (p.actor t.2).toEquiv
  let f := fun t : ℕ × p.ι => u t.1
  have ha : 0 ≤ a := scale_nonneg _ _ hA he
  have hmoved : ∀ i ∈ xs, P (f i) ∧ P (Word.moved g f i) ∧ (g i)⁻¹ ∈ entries p := by
    intro i _
    exact ⟨(hu i.1).mono (by norm_num) (le_mul_of_one_le_left ha (actorCost_ge r)),
      (hv i).mono (by norm_num) le_rfl, entries_mem p i.2⟩
  have hr := Word.ratios_rep xs g f P (entries p) hmoved
  rw [hx] at hr
  have he' := ratio_le r hm hA he
  have hpos := mul_nonneg (zero_le_one.trans (actorCost_ge r)) ha
  exact hr.mono (fun _ h => (small_short hpos (he'.trans hw) h).mono le_rfl he')
    (fun _ h => h) le_rfl

end Critical.Average
