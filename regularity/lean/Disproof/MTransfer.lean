import Disproof.MDefs
import Mathlib.Data.Finsupp.SMul
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
A finite set of possible two-bar positions has finitely many equality patterns.
On one infinite subsequence, relabeling the terms in one coordinate gives
the actual sequence-valued chain identity, including arbitrary integer weights.
-/

noncomputable section

namespace HTNegative.M
open Filter

private theorem relabel {ι : Type} [Finite ι] (labels : ℕ → ι → D × D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : D × D → Maps × Maps,
      ∀ i, R (labels (φ 0) i) =
        ((fun n => (labels (φ n) i).1), (fun n => (labels (φ n) i).2)) := by
  classical
  let mask : ℕ → ι → ι → Prop := fun n i j => labels n i = labels n j
  have hf : ∃ᶠ n in atTop, ∃ c, mask n = c :=
    (Eventually.of_forall fun n => ⟨mask n, rfl⟩).frequently
  obtain ⟨c, hc⟩ := frequently_exists.mp hf
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop hc
  let seq : ι → Maps × Maps :=
    fun i => ((fun n => (labels (φ n) i).1), (fun n => (labels (φ n) i).2))
  have he : seq.FactorsThrough (labels (φ 0)) := by
    intro i j hij
    have h : ∀ n, labels (φ n) i = labels (φ n) j := by
      intro n
      exact (congrFun (congrFun ((hm 0).trans (hm n).symm) i) j).mp hij
    exact Prod.ext (funext fun n => congrArg Prod.fst (h n))
      (funext fun n => congrArg Prod.snd (h n))
  exact ⟨φ, hφ, Function.extend (labels (φ 0)) seq (fun _ => (1,1)),
    he.extend_apply _⟩

private lemma uniform_of_ctrl {C : ℕ} {f : Maps} (h : ∀ n, ctrl C (f n)) :
    uniformD f := by
  have hC : (C : ℝ) ≤ max (C : ℝ) 1 := le_max_left _ _
  exact ⟨max (C : ℝ) 1, le_max_right _ _, fun n =>
    ⟨(h n).1.mono hC hC, (h n).2.mono hC hC⟩⟩

/-- A fixed filling shape in every coordinate gives a filling over uniformly
controlled sequences after restriction to a strictly increasing subsequence. -/
theorem transfer {k : ℕ} {w : Fin k → ℤ} {m C : ℕ} {F G : Maps}
    (h : ∀ n, Shape k w m C (F n) (G n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (a b d : Fin k → Maps),
      (∀ i, uniformD (a i) ∧ uniformD (b i) ∧ uniformD (d i)) ∧
      (m:ℤ) • (Finsupp.single (F ∘ φ,G ∘ φ) (1:ℤ) -
        Finsupp.single (G ∘ φ,F ∘ φ) 1) =
      ∑ i, w i • (Finsupp.single (b i,d i) (1:ℤ) -
        Finsupp.single (a i * b i,d i) 1 +
        Finsupp.single (a i,b i * d i) 1 - Finsupp.single (a i,b i) 1) := by
  classical
  unfold Shape at h
  choose A B D' hb hw using h
  let labels : ℕ → Bool ⊕ (Fin k × Bool × Bool) → D × D
    | n, .inl false => (F n, G n)
    | n, .inl true => (G n, F n)
    | n, .inr (i, false, false) => (B n i, D' n i)
    | n, .inr (i, false, true) => (A n i * B n i, D' n i)
    | n, .inr (i, true, false) => (A n i, B n i * D' n i)
    | n, .inr (i, true, true) => (A n i, B n i)
  obtain ⟨φ, hφ, R, hR⟩ := relabel labels
  let a : Fin k → Maps := fun i n => A (φ n) i
  let b : Fin k → Maps := fun i n => B (φ n) i
  let d : Fin k → Maps := fun i n => D' (φ n) i
  refine ⟨φ, hφ, a, b, d, fun i => ⟨uniform_of_ctrl (C:=C) (fun n => (hb (φ n) i).1),
    uniform_of_ctrl (C:=C) (fun n => (hb (φ n) i).2.1),
    uniform_of_ctrl (C:=C) (fun n => (hb (φ n) i).2.2)⟩, ?_⟩
  have hFG : R (F (φ 0), G (φ 0)) = (F ∘ φ, G ∘ φ) := hR (.inl false)
  have hGF : R (G (φ 0), F (φ 0)) = (G ∘ φ, F ∘ φ) := hR (.inl true)
  have h₀ (i) : R (B (φ 0) i, D' (φ 0) i) = (b i, d i) := hR (.inr (i,false,false))
  have h₁ (i) : R (A (φ 0) i * B (φ 0) i, D' (φ 0) i) = (a i * b i, d i) :=
    hR (.inr (i,false,true))
  have h₂ (i) : R (A (φ 0) i, B (φ 0) i * D' (φ 0) i) = (a i, b i * d i) :=
    hR (.inr (i,true,false))
  have h₃ (i) : R (A (φ 0) i, B (φ 0) i) = (a i, b i) := hR (.inr (i,true,true))
  have H := congrArg (Finsupp.mapDomain R) (hw (φ 0))
  simpa only [torus, bd, edge, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    hFG, hGF, h₀, h₁, h₂, h₃] using H

end HTNegative.M
