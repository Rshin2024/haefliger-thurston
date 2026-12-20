import SharpBand
import WeightedCELower

/-!
# Exact criterion for the degree-two transition

All notations use a,q for the lower weights and N,R for the upper
cutoffs of the source and target, respectively. The two sample-field
hypotheses are algebraic statements, not homology classes.
-/

namespace HaefligerThurston.Sharp
noncomputable section
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M}
  {J A : Type} [Fintype J] [DecidableEq J] [CommRing A] [Algebra ℚ A]
  {C : Chart J A} {S T U V : Submodule ℚ (J → A)}
  {a q N R : ℕ} {F : GradedMap G D}

def KillsTwo (F : GradedMap G D) (a q N R : ℕ) :=
  ∀ z ∈ G.band a N 2, G.bd N z = 0 →
    ∃ y ∈ D.band q R 3, D.bd R y = D.cut R (F.chain z)

theorem empty_window (h : R ≤ a) : KillsTwo F a q N R := by
  intro z hz _
  refine ⟨0, Submodule.zero_mem _,?_⟩
  rw [map_zero]
  have hy := F.send_pos (band_pos hz)
  symm
  refine pos_eq (D.cut R) 0 hy ?_
  intro t v hv
  refine part_eq _ _ hv ?_
  intro xs hxs hl _
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hl
  have e := hxs x (by simp)
  exact cut_kills ⟨x,by simp,by omega⟩

/-- Characterization under a collar system and two witnessed test pairs. -/
theorem criterion [Nontrivial J] {P : Current D (vfBracket C) S}
    {T₀ : Submodule ℚ (J → A)}
    (H : Inclusion F P T V U a) (src : Current G (vfBracket C) T₀)
    (sep : ∃ X Y, Y ∈ T₀ ∧ vfBracket C X Y = 0 ∧
        LinearIndependent ℚ ![F.f (src.T a X), F.f (src.T a Y)])
    (br : ∃ X Y, Y ∈ T₀ ∧ F.f (src.T (max N (2*a)) (vfBracket C X Y)) ≠ 0)
    (hq : q ≤ a) (hr : R ≤ N) :
    KillsTwo F a q N R ↔ (R ≤ a ∨ (2*q ≤ a ∧ R+q ≤ max N (2*a))) := by
  constructor
  · intro h
    by_cases e : R ≤ a
    · exact Or.inl e
    refine Or.inr ⟨?_,?_⟩
    · by_contra! hs
      obtain ⟨X,Y,hY,h0,ind⟩ := sep
      obtain ⟨z,hz,dc,s⟩ := src.lower_bound F hY h0 ind (lt_of_not_ge e) hr hs
      exact s (h z hz dc)
    · by_contra! hs
      obtain ⟨X,Y,hY,ne⟩ := br
      obtain ⟨z,hz,dc,s⟩ := src.upper_bound F hY ne hq hr hs
      exact s (h z hz dc)
  · rintro (empty | ⟨ha,hN⟩)
    · exact empty_window empty
    · exact fun _ hz hc => H.degree_two ha hN hz hc

end
end HaefligerThurston.Sharp
