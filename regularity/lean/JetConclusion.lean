import SharpOneIff
import WeightedCEBandComplex
import WeightedCENilpotent

/-! Degree-one and -two statements for the actual nilpotent Lie algebra
and the jet coefficient system with shrinking supports. -/
noncomputable section
namespace HaefligerThurston
open WeightedCE WeightedCE.Grading

namespace Sharp
variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing H] [LieAlgebra ℚ H]
    {G : Grading L} {D : Grading H} {a b N M : ℕ}

abbrev projected (F : GradedMap G D) (h : b ≤ a) (k : M ≤ N) :=
  F.projection (ha:=Int.natCast_nonneg a) (hb:=Int.natCast_nonneg b)
      (Int.ofNat_le.mpr h) (Int.ofNat_le.mpr k)

lemma projected_one (F : GradedMap G D) (h : b ≤ a) (k : M ≤ N) :
    Kills (projected F h k) 1 ↔ One.Kills F a b N M :=
  (F.projection_iff _ _ 1)

lemma projected_two (F : GradedMap G D) (h : b ≤ a) (k : M ≤ N) :
    Kills (projected F h k) 2 ↔ transition F h k = 0 :=
  (F.projection_iff _ _ 2).trans (transition_zero F h k).symm

end Sharp
open Sharp

namespace Jets.Supports
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  (D : Supports ι A) (J : Type) {s t : ℝ}

theorem first_window [Nonempty ι] (hs : 0 ≤ s) (h : s<t) {b d M N : ℕ}
    (hd : b ≤ d) (hMN : M ≤ N) (hdN : d < N) :
    Kills (projected (D.inclusion J hs h) hd hMN) 1 ↔ min (2*b) M ≤ d := by
  rw [projected_one]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let x := (3*s+t)/4
  let y := (s+t)/2
  let z := (s+3*t)/4
  have hx : s < x := by unfold x;linarith
  have hy : x < y := by unfold x y;linarith
  have hz : y < z := by unfold y z;linarith
  have hz' : z < t := by unfold z;linarith
  exact Sharp.One.first_iff (D.start J hs) (D.jcollar J hs hx)
    (D.jcollar J (hs.trans hx.le) hy)
    (D.jcollar J ((hs.trans hx.le).trans hy.le) hz)
    (D.jcollar J (((hs.trans hx.le).trans hy.le).trans hz.le) hz')
    (D.test_mem J i) (D.test_square J) hdN

end Jets.Supports

namespace Width
variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] (J : Type) {s t : ℝ}

/-- Both criteria on the actual algebras of families with collars 1+sβ.
Each Kills is the chain-level assertion on all cycles of the specified degree. -/
theorem sharp_both (hs : 0 ≤ s) (h : s<t) {b d M N : ℕ}
    (hd : b ≤ d) (hMN : M ≤ N) (hdN : d < N) :
    (Kills (projected ((system ι).inclusion J hs h) hd hMN) 1 ↔ min (2*b) M ≤ d) ∧
    (Kills (projected ((system ι).inclusion J hs h) hd hMN) 2 ↔
      M ≤ d ∨ (2*b ≤ d ∧ M+b ≤ max N (2*d))) :=
  ⟨(system ι).first_window J hs h hd hMN hdN,
   (projected_two _ hd hMN).trans (sharp_jets ι J hs h hd hMN)⟩

/-- The exact two homology inputs to the word construction at precision N>4. -/
theorem stages {s₀ s₁ s₂ : ℝ} (hs : 0 ≤ s₀) (h : s₀<s₁) (k : s₁<s₂) {N : ℕ}
    (hN : 4<N) :
    Kills (projected ((system ι).inclusion (Fin 1 × ι) hs h)
      (show (2:ℕ) ≤ 4 by decide) (le_refl (N+1))) 1 ∧
    Kills (projected ((system ι).inclusion (Fin 2 × ι) (hs.trans h.le) k)
      (show (1:ℕ) ≤ 2 by decide) (show N ≤ N+1 by omega)) 2 := by
  constructor
  · apply ((system ι).first_window (Fin 1 × ι) hs h (b:=2) (d:=4) (by decide)
      (le_refl (N+1)) (by omega)).mpr
    omega
  · rw [projected_two]
    exact word_input ι (hs.trans h.le) k N

end Width
end HaefligerThurston
