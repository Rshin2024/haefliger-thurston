import FiniteDirect.EvenData
import FiniteCritical.WordRatio
import FiniteCritical.FiniteWord

/-!
# Finite halving by moving the increments to disjoint regions

All coordinates used to move a letter are chosen before the input map.
The half-size estimate enters through a finite family of moved letters
in Euclidean n-space at the prescribed differentiability order r.
-/
noncomputable section
namespace HTFamily.G.Packing
open Critical

theorem halves_of_moves {n r : ℕ} {ι : Type} (xs : List ι) (T : ι → D n)
    (hT : ∀ i, Actor 6 (T i)) {d : ℝ} (hd : 0 < d)
    (split : ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ f : D n, Small r 1 ε f →
      ∃ g : ι → D n, (xs.map g).prod = f ∧
        (∀ i, Small r 6 ε (g i) ∧ Small r 6 ε (Word.moved T g i)) ∧
        Small r 1 (ε/2) ((xs.map (Word.moved T g)).prod)) :
    Halves (E n) r := by
  let C : ℝ := (((xs.length+2:ℕ):ℝ) + 1) * letterCost r
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by simp; positivity) (letter_one _)
  have hcp := zero_lt_one.trans_le hc
  let F := xs.map fun i => (T i)⁻¹
  have hf (x) (hx : x ∈ F) : Actor 6 x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (hT i).inv
  refine ⟨6, C, min d (1/C), F, 2*xs.length,
    by norm_num, hc, lt_min hd (by positivity), hf, ?_⟩
  intro ε he small f h
  obtain ⟨g,hg,hm,hs⟩ := split ε he (le_min_iff.mp small).1 f h
  refine ⟨_,hs,?_⟩
  have bound : C * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hcp).mp (le_min_iff.mp small).2
  have e := Word.ratios_rep xs T g (Small r 6 ε) F (fun i hi =>
    ⟨(hm i).1, (hm i).2, List.mem_map.mpr ⟨i,hi,rfl⟩⟩)
  rw [hg] at e
  exact e.mono (fun _ ha => small_short he.le bound ha) (fun _ hx => hx) le_rfl

end HTFamily.G.Packing
