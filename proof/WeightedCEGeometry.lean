import WeightedCEBasisRows

/-!
# The geometric input and the weighted CE conclusion

The chart radius runs from r to 2r. A dense interval of intermediate
radii implements the induction. Single-ball contractions, global
contractions, and truncated homology vanishing are conclusions.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading Balls

variable {X ι L : Type} [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℚ L] {δ : ℝ} {n : ℕ} {G : Grading L}

abbrev Level := Set.Icc (1 : ℝ) 2

def ballLevels (V : Set X → Submodule ℚ L) (c : ι → X) (i : ι) (r : ℝ)
    (s : Level) := V (region c {i} (s.val * r))

structure Geometry (G : Grading L) (X ι : Type) [PseudoMetricSpace X] [Fintype ι]
    [DecidableEq ι] (δ : ℝ) (n : ℕ) where
  V : Set X → Submodule ℚ L
  mono : Monotone V
  stable : ∀ S, Stable (V S)
  empty : V ∅ = ⊥
  full : V Set.univ = ⊤
  commute : ∀ S T, Disjoint S T → Distant (V S) (V T)
  c : ι → X
  positive : 0 < δ
  part : Partition ι L
  graded : ∀ i, G.Graded (part.θ i)
  localize : ∀ i x, part.θ i x ∈ V (region c {i} δ)
  inactive : ∀ i S, (¬∃ y ∈ S, dist y (c i) ≤ δ) → ∀ x ∈ V S, part.θ i x = 0
  split : ∀ i K r, 0 < r → i ∉ K → Far c (insert i K) r → ∃ θ : L →ₗ[ℚ] L,
      G.Graded θ ∧ (∀ x ∈ V (region c {i} r), θ x = x) ∧
      (∀ x ∈ V (region c K r), θ x = 0) ∧
      (∀ x ∈ V (region c (insert i K) r), θ x ∈ V (region c {i} r) ∧
        x-θ x ∈ V (region c K r))
  models : ∀ i r, 0 < r → r ≤ radius δ n →
    ∀ s t : Level, s < t → ∃ stop, s < stop ∧ ∃ O,
      Corridor G (ballLevels V c i r) stop t O ∧
      HasBasisModel G (ballLevels V c i r s) O (ballLevels V c i r t) n

namespace Geometry
variable (X₀ : Geometry G X ι δ n)

theorem ball (i : ι) (r : ℝ) (hr : 0 < r) (hr' : r ≤ radius δ n) :
    UniformLocal G (X₀.V (region X₀.c {i} r)) (X₀.V (region X₀.c {i} (2*r))) n := by
  let _ : DenselyOrdered Level := by
    constructor
    intro a b h
    obtain ⟨t,at',tb⟩ := exists_between (show a.val < b.val from h)
    exact ⟨⟨t,a.property.1.trans at'.le,tb.le.trans b.property.2⟩,at',tb⟩
  let a : Level := ⟨1,by constructor <;> norm_num⟩
  let b : Level := ⟨2,by constructor <;> norm_num⟩
  have h := basis_contraction (X₀.models i r hr hr') a b (by change (1:ℝ) < 2; norm_num)
  simpa only [ballLevels,a,b,one_mul] using h

def atlas : Atlas X ι L δ n where
  V := X₀.V
  mono := X₀.mono
  stable := X₀.stable
  empty := X₀.empty
  full := X₀.full
  commute := X₀.commute
  c := X₀.c
  positive := X₀.positive
  part := X₀.part
  localize := X₀.localize
  inactive := X₀.inactive
  split := by
    intro i K r h e f
    obtain ⟨θ,_,q⟩ := X₀.split i K r h e f
    exact ⟨θ,q⟩
  ball := by
    intro i r h e
    obtain ⟨_,_,f⟩ := X₀.ball i r h e
    obtain ⟨H,_,c,_⟩ := f 1 le_rfl
    exact ⟨H,c⟩

theorem weighted : WeightedAtlas X₀.atlas G := by
  refine ⟨X₀.graded,X₀.split,?_⟩
  intro i r h e
  obtain ⟨C,hC,f⟩ := X₀.ball i r h e
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨H,_,c,w⟩ := f b hb
  exact ⟨H,c,w⟩

include X₀ in
theorem contraction : ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H,
    ContractsOn ⊤ ⊤ n H ∧ Window G (C*b) b n H :=
  X₀.weighted.torus_window

include X₀ in
theorem comparison :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∀ a N U : ℤ, C*b ≤ a → U+(C-1)*b ≤ N →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z ∈ G.band a N k, G.bd N z = 0 →
        ∃ y ∈ G.band b U (k+1), G.bd U y = G.cut U z :=
  X₀.weighted.torus_cap

end Geometry
end
end HaefligerThurston.WeightedCE
