import WeightedCEOperators

/-!
# Bounding every horizontal lift by its finite basis support

The only operator estimates are on generators of the scalar ring.
No loss estimate is assumed on any chosen homotopy or its iterates.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading Words

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {G : Grading M}
  {I O J : Submodule ℚ M} {n q : ℕ} {α : Type}
  {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
  {P B : ∀ b, Submodule ℚ (L b)}
  {S : ∀ b, Semidirect (P b) (B b)} {Q : ∀ b, Preliminary I O J (B b)}
  {D : Words G S Q α}

def basicInputs (R : Scheme S (q+1) n) (A : Tracks R.R R.T) (s : Finset R.ι)
    (b r w : ℤ) : Submodule ℚ (Bal R.R R.A (R.T b)) :=
  Submodule.span ℚ {z | ∃ i ∈ s, ∃ y ∈ A.Y b r w, z = Bal.pair R.R (R.C.b i) y}

/-- Frames are the finitely many direction choices used to encode a
fixed polynomial prefix. A decoder sends an individual basis vector
and an external coefficient to a word with that polynomial prefix.
The external action is bounded on a set of scalar-ring generators. -/
structure BasisRows (D : Words G S Q α) (R : Scheme S (q+1) n) where
  A : Tracks R.R R.T
  generators : Set R.R
  gen : Subring.closure generators = ⊤
  test : ∀ c ∈ generators, A.Bounded c
  label : R.ι → α
  degree : ∀ i, D.deg (label i) = R.C.i i
  frames : ∀ j, ∃ s : Finset R.ι, (∀ i ∈ s, R.C.i i = D.deg j) ∧
    ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, 1 ≤ r → ∀ w : ℤ, 0 ≤ w →
      ∀ z ∈ D.page b j q r w, (R.model b).lift z ∈ basicInputs R A s b r w
  decode : ∀ i, ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, 1 ≤ r → ∀ w : ℤ, 0 ≤ w →
    ∀ y ∈ A.Y b r w, (R.model b).lower (Bal.pair R.R (R.C.b i) y) ∈ D.page b (label i) q r w

namespace BasisRows
variable {R : Scheme S (q+1) n} (F : BasisRows D R)

include F in
theorem finite_image (h : R.Lifts) (j : α) :
    ∃ labels : Finset α, ∃ d : ℤ, 0 ≤ d ∧ (∀ l ∈ labels, D.deg l = D.deg j + 1) ∧
    ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, (d+1)*b ≤ r → ∀ w : ℤ, 0 ≤ w →
      ∀ z ∈ D.page b j q r w, R.realize h b z ∈ ⨆ l ∈ labels, D.page b l q (r-d*b) w := by
  classical
  obtain ⟨s,hs,basic⟩ := F.frames j
  let expansion (i : R.ι) := R.C.b.repr (h.val (R.C.b i))
  let targets := s.biUnion (fun i => (expansion i).support)
  let labelSet := targets.image F.label
  have levels (l : α) (hl : l ∈ labelSet) : D.deg l = D.deg j + 1 := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨i,hi,ki⟩ := Finset.mem_biUnion.mp hk
    have a := h.property.1 _ _ _ (R.C.basis_mem i)
    have e := (R.C.coords _ _ _ a k ki).1
    rw [F.degree,e,hs _ hi]
  choose cost nonneg acts using F.A.of_generators F.generators F.gen F.test
  let d := ∑ u ∈ s ×ˢ targets, cost (expansion u.1 u.2)
  have d0 : 0 ≤ d := Finset.sum_nonneg (fun u _ => nonneg _)
  refine ⟨labelSet,d,d0,levels,?_⟩
  intro b hb r hr w hw z hz
  let W := ⨆ l ∈ labelSet, D.page b l q (r-d*b) w
  let g := (R.model b).lower ∘ₗ Bal.extend (R.T b) h.val
  have h1 : 1 ≤ r-d*b := by rw [add_mul,one_mul] at hr; omega
  have h2 := mul_nonneg d0 (by omega : 0 ≤ b)
  have src := basic b hb r (by omega) w hw z hz
  unfold Scheme.realize
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  change g ((R.model b).lift z) ∈ W
  rw [← Submodule.mem_comap]
  suffices inc : basicInputs R F.A s b r w ≤ W.comap g from inc src
  unfold basicInputs
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,y,hy,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  unfold g
  rw [LinearMap.comp_apply,Bal.extend_pair]
  have e : (∑ k ∈ (expansion i).support, (expansion i k) • R.C.b k) = h.val (R.C.b i) := by
    have rep := R.C.b.linearCombination_repr (h.val (R.C.b i))
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at rep
    exact rep
  rw [← e,Bal.pair_sum,map_sum]
  apply Submodule.sum_mem
  intro k hk
  have kt : k ∈ targets := Finset.mem_biUnion.mpr ⟨i,hi,hk⟩
  have le : cost (expansion i k) ≤ d :=
    Finset.single_le_sum (s := s ×ˢ targets) (a := (i,k)) (f := fun u : R.ι × R.ι => cost (expansion u.1 u.2))
      (fun u _ => nonneg _) (Finset.mem_product.mpr ⟨hi,kt⟩)
  rw [Bal.balance]
  have applyop := (acts (expansion i k)).weaken le b hb r hr w hw y hy
  have out := F.decode k b hb _ h1 w hw _ applyop
  have inc : D.page b (F.label k) q (r-d*b) w ≤ W :=
    le_iSup₂ (f := fun l (_ : l ∈ labelSet) => D.page b l q (r-d*b) w) (F.label k)
      (Finset.mem_image_of_mem _ kt)
  exact inc out

end BasisRows

namespace Family
variable {R : Family S n}

theorem horizontal_step (frames : ∀ q (hq : q < n), BasisRows D (R.rows q hq))
    (h : R.Choices) : FiniteStep D n (R.horizontal h) := by
  intro j q range
  have hq : q < n := by omega
  obtain ⟨s,d,h0,sizes,f⟩ := (frames q hq).finite_image (h q hq) j
  refine ⟨s,d,h0,sizes,?_⟩
  intro b hb r hr w hw z hz
  rw [horizontal,(S b).assemble_bi _ hq (D.page_bi hw hz),row,dite_eq_left hq]
  exact f b hb r hr w hw z hz

end Family

structure BasisModel (G : Grading M) (I O J : Submodule ℚ M) (n : ℕ)
    (L : ℤ → Type) [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)] where
  P : ∀ b, Submodule ℚ (L b)
  B : ∀ b, Submodule ℚ (L b)
  S : ∀ b, Semidirect (P b) (B b)
  rows : Family S n
  chart : ∀ b, Preliminary I O J (B b)
  label : Type
  words : Words G S chart label
  frames : ∀ q (hq : q < n), BasisRows words (rows.rows q hq)

def BasisModel.table (R : BasisModel G I O J n L) : TableModel G I O J n L where
  P := R.P
  B := R.B
  S := R.S
  rows := R.rows
  chart := R.chart
  label := R.label
  words := R.words
  finite := Family.horizontal_step R.frames

theorem BasisModel.rough (R : BasisModel G I O J n L) : Rough G I O J n :=
  R.table.rough

inductive HasBasisModel (G : Grading M) (I O J : Submodule ℚ M) (n : ℕ) : Prop
  | mk {X : ℤ → Type} [∀ b, LieRing (X b)] [∀ b, LieAlgebra ℚ (X b)]
      (R : BasisModel G I O J n X)

theorem basis_contraction {R : Type} [LinearOrder R] [DenselyOrdered R] {F : R → Submodule ℚ M}
    (input : ∀ s t, s < t → ∃ stop, s < stop ∧ ∃ O, Corridor G F stop t O ∧
      HasBasisModel G (F s) O (F t) n) :
    ∀ s t, s < t → UniformLocal G (F s) (F t) n := by
  refine weighted_support_induction ?_
  intro s t h
  obtain ⟨stop,hs,O,c,⟨Q⟩⟩ := input s t h
  exact ⟨_,hs,_,c,Q.rough⟩

end
end HaefligerThurston.WeightedCE
