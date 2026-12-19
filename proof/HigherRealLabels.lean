import HigherRealCosts

/-! Polynomial words as labels and finite expansions of a universal
lift on any fixed polynomial prefix. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module ExteriorAlgebra Pinned Pinned.Universal

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
    {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
    {P B : ∀ b, Submodule ℚ (L b)} {R : Type} [Fintype R]
    (G : Grading M) (S : ∀ b, Semidirect (P b) (B b))
    (Q : ∀ b, Preliminary I O J (B b))

abbrev Prefix (R : Type) := Σ i : ℕ, Fin i → Positive R ℚ

structure ChartLetters (R : Type) [Fintype R] where
  polynomial : ∀ b, Letters (P b) (Positive R ℚ)
  positive : ∀ b, 1 ≤ b → ∀ x, (Q b).cutoff ((polynomial b).put x) ∈ G.lower b
  ordinary : ∀ b, 1 ≤ b → ∀ a : ℤ, ∀ x ∈ G.lower a, (Q b).ordinary x ∈ B b ∧
    (Q b).cutoff ((Q b).ordinary x) ∈ G.lower a

namespace ChartLetters
variable {G Q} (D : ChartLetters (P:=P) G Q R)

def word (b : ℤ) (j : Prefix R) : E (L b) :=
  ExteriorAlgebra.map (D.polynomial b).put (ιMulti ℚ j.1 j.2)

lemma word_mem (b : ℤ) (j : Prefix R) : D.word b j ∈ W (P b) j.1 := by
  rw [word,map_apply_ιMulti]
  exact wedge_mem fun _ => (D.polynomial b).land _

def labels : Words G S Q (Prefix R) where
  deg j := j.1
  poly := D.word
  empty := ⟨0,0⟩
  deg_empty := rfl
  poly_empty _ := by simp [word]
  in_P := D.word_mem
  positive b hb j := by
    rw [word,map_apply_ιMulti,map_apply_ιMulti]
    exact wedge_mem fun a => D.positive b hb (j.2 a)
  ordinary := D.ordinary

end ChartLetters

namespace PolynomialRow

variable {A V : Type} [AddCommGroup V] [Module ℚ V]

lemma finite_span (u : A → V) {v : V} (hv : v ∈ Submodule.span ℚ (Set.range u)) :
    ∃ s : Finset A, v ∈ Submodule.span ℚ (u '' (s : Set A)) := by
  classical
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨{a},Submodule.subset_span ⟨a,Finset.mem_singleton_self a,rfl⟩⟩
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add _ _ _ _ h k =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := k
    refine ⟨s ∪ t,Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono (Set.image_mono (show (s:Set A) ⊆ ↑(s∪t) from
        fun _ h => Finset.mem_union.mpr (.inl h))) hs
    · exact Submodule.span_mono (Set.image_mono (show (t:Set A) ⊆ ↑(s∪t) from
        fun _ h => Finset.mem_union.mpr (.inr h))) ht
  | smul c _ _ h =>
    obtain ⟨s,hs⟩ := h
    exact ⟨s,Submodule.smul_mem _ _ hs⟩

lemma finite_group {D : Type} [Fintype D] (u : A → V) (w : D → V)
    (h : ∀ d, w d ∈ Submodule.span ℚ (Set.range u)) :
    ∃ s : Finset A, ∀ d, w d ∈ Submodule.span ℚ (u '' (s : Set A)) := by
  classical
  choose t ht using fun d => finite_span u (h d)
  refine ⟨Finset.univ.biUnion t,fun d => ?_⟩
  exact Submodule.span_mono (Set.image_mono (show (t d:Set A) ⊆ ↑(Finset.univ.biUnion t)
    from fun _ h => Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,h⟩)) (ht d)

variable [DecidableEq R] {q : ℕ}

abbrev Atom (R : Type) [Fintype R] [DecidableEq R] (q i : ℕ) :=
  (Fin i → Positive R ℚ) × Coefficients R (Fin q)

def entry {i : ℕ} (v : Atom R q i) : Chains R (Fin q) := CE.pure ℚ v.1 v.2

lemma expand (F : Table R (Fin q)) (hf : Natural.Raises F) (j : Prefix R) :
    ∃ s : Finset (Atom R q (j.1+1)), ∀ κ, F κ (ιMulti ℚ j.1 j.2) ∈
      Submodule.span ℚ (entry '' (s : Set (Atom R q (j.1+1)))) := by
  apply finite_group entry
  intro κ
  refine Submodule.span_mono ?_ (hf _ κ j.2)
  rintro _ ⟨f,v,rfl⟩
  exact ⟨(f,v),rfl⟩

end PolynomialRow

variable {G S Q} [DecidableEq R]

structure PolynomialRow (D : ChartLetters (P:=P) G Q R) (q : ℕ) where
  Y : Type
  [add : AddCommGroup Y]
  [mod : Module ℚ Y]
  levels : Levels Y
  ops : ℤ → System R (Fin q) Y
  cells : ∀ b, Bridge (D.polynomial b) (B b) (q+1) (ops b).Fiber
  controlled : Controlled levels ops
  enter : ∀ b, 1 ≤ b → ∀ r w, 0 ≤ w →
    ∀ v ∈ markedIn (Words.fields G Q b (r+w)) (Words.fields G Q b r) q,
      ∀ κ, (ops b).unpack ((cells b).encode v) κ ∈ levels.atLevel b r w
  exit : ∀ b, 1 ≤ b → ∀ r w, 0 ≤ w →
    ∀ v, (∀ κ, (ops b).unpack v κ ∈ levels.atLevel b r w) →
      (cells b).decode v ∈ markedIn (Words.fields G Q b (r+w)) (Words.fields G Q b r) q

attribute [instance] PolynomialRow.add PolynomialRow.mod

end HaefligerThurston.WeightedCE
