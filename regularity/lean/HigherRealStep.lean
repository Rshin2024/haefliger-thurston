import HigherRealLabels

/-! The universal table has finitely many outgoing labels and uniformly
bounded Laurent loss at each input word, independently of the scale. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module ExteriorAlgebra Pinned Pinned.Universal

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
    {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
    {P B : ∀ b, Submodule ℚ (L b)} {R : Type} [Fintype R] [DecidableEq R]
    {G : Grading M} (S : ∀ b, Semidirect (P b) (B b))
    {Q : ∀ b, Preliminary I O J (B b)} {D : ChartLetters (P:=P) G Q R}
    {q : ℕ}

namespace PolynomialRow
variable (A : PolynomialRow D q) (F : Table R (Fin q))

def op (b : ℤ) : End ℚ (E (L b)) :=
  (A.cells b).run (S b) (Natural.run (A.ops b).target F)

lemma horizontal (hf : Works F) (b : ℤ) : HorizontalAt (S b) (q+1) (Fintype.card R) (A.op S F b) := by
  intro i hi z hz
  have h : Fintype.card (Fin q) + i < Fintype.card R := by rw [Fintype.card_fin];omega
  exact (A.cells b).horizontal (S b) _ (fun _ hv => Natural.run_grade _ F hf.1 hv)
    (hf.2 (A.ops b) i h) _ hz

lemma cost {i : ℕ} (s : Finset (Atom R q i)) :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ u ∈ s, ∀ b : ℤ, 1 ≤ b → ∀ r w, 0 ≤ w →
      ∀ y ∈ A.levels.atLevel b r w, ∀ κ,
        (A.ops b).unpack ((A.ops b).evalMap y u.2) κ ∈ A.levels.atLevel b (r-d*b) w := by
  classical
  choose c hc h using fun u : Atom R q i => A.controlled.evaluate u.2
  let d := s.sum c
  refine ⟨d,Finset.sum_nonneg (fun a _ => hc a),?_⟩
  intro u hu b hb r w hw y hy κ
  have hle : c u ≤ d := Finset.single_le_sum (f:=c) (fun a _ => hc a) hu
  apply A.levels.lower _ (r-c u*b) _ _ (sub_le_sub_left (mul_le_mul_of_nonneg_right hle
    (by omega : 0 ≤ b)) _)
  exact h _ _ hb _ _ hw _ hy _

lemma step (hf : Natural.Raises F) (j : Prefix R) :
    ∃ labels : Finset (Prefix R), ∃ d : ℤ, 0 ≤ d ∧
      (∀ l ∈ labels, l.1 = j.1+1) ∧
      ∀ b : ℤ, 1 ≤ b → ∀ r w, 0 ≤ w → ∀ z ∈ (D.labels S).page b j q r w,
        A.op S F b z ∈ ⨆ l ∈ labels, (D.labels S).page b l q (r-d*b) w := by
  classical
  obtain ⟨s,hs⟩ := expand F hf j
  obtain ⟨d,hd,hm⟩ := A.cost s
  let label := fun t : Atom R q (j.1+1) => (⟨j.1+1,t.1⟩ : Prefix R)
  let labels := s.image label
  refine ⟨labels,d,hd,?_,?_⟩
  · intro l hl
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hl
    rfl
  intro b hb r w hw z hz
  obtain ⟨v,hv,rfl⟩ := hz
  let T := ⨆ l ∈ labels, (D.labels S).page b l q (r-d*b) w
  change (A.cells b).down (Natural.run (A.ops b).target F
    ((A.cells b).up (S b) (D.word b j * v))) ∈ T
  rw [Bridge.up_pair _ _ (D.word_mem _ _) (Words.supported hw hv),
    ChartLetters.word,Letters.get_put,System.run_pair,map_sum]
  apply Submodule.sum_mem
  intro κ _
  let y := (A.ops b).unpack ((A.cells b).encode v) κ
  have hy : y ∈ A.levels.atLevel b r w := A.enter b hb r w hw v hv κ
  let g := (A.cells b).down.comp
    (Natural.transfer (Positive R ℚ) ((A.ops b).evalMap y))
  suffices h : Submodule.span ℚ (entry '' (s : Set (Atom R q (j.1+1)))) ≤ T.comap g from
    h (hs κ)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,ht,rfl⟩
  have hle : (D.labels S).page b (label t) q (r-d*b) w ≤ T :=
    le_iSup₂ (f:=fun l (_ : l ∈ labels) => (D.labels S).page b l q (r-d*b) w) (label t)
      (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  have he := A.exit b hb (r-d*b) w hw ((A.ops b).evalMap y t.2) (hm t ht b hb r w hw y hy)
  rw [SetLike.mem_coe,Submodule.mem_comap]
  apply hle
  rw [show g (entry t) = D.word b (label t) * (A.cells b).decode ((A.ops b).evalMap y t.2)
    from (A.cells b).down_pair _ _]
  exact Words.page_mem (D:=D.labels S) (j:=label t) he

end PolynomialRow
end HaefligerThurston.WeightedCE
