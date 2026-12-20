import Family.MManyDefs
import Family.AInterface
import Mathlib.Data.Finsupp.SMul
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
A finite set of possible two-bar positions has finitely many equality patterns.
On one infinite subsequence, relabeling the terms in one coordinate gives
the actual sequence-valued chain identity, including arbitrary integer weights.
-/

noncomputable section

namespace HTFamily.Many
open Filter M

variable {d : ℕ}

private theorem relabel {ι : Type} [Finite ι] (labels : ℕ → ι → D d × D d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : D d × D d → Maps d × Maps d,
      ∀ i, R (labels (φ 0) i) =
        ((fun n => (labels (φ n) i).1), (fun n => (labels (φ n) i).2)) := by
  classical
  let mask : ℕ → ι → ι → Prop := fun n i j => labels n i = labels n j
  have hf : ∃ᶠ n in atTop, ∃ c, mask n = c :=
    (Eventually.of_forall fun n => ⟨mask n, rfl⟩).frequently
  obtain ⟨c, hc⟩ := frequently_exists.mp hf
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop hc
  let seq : ι → Maps d × Maps d :=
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

private lemma uniform_of_ctrl {C : ℕ} {f : Maps d} (h : ∀ n, ctrl C (f n)) :
    uniformD f := by
  have hC : (C : ℝ) ≤ max (C : ℝ) 1 := le_max_left _ _
  exact ⟨max (C : ℝ) 1, le_max_right _ _, fun n =>
    ⟨(h n).1.mono hC hC, (h n).2.mono hC hC⟩⟩

/-- Pass a fixed filling of a finite integral combination to one common subsequence.
All torus terms and all faces of the filling use the same equality pattern. -/
theorem transfer {k l : ℕ} {w : Fin k → ℤ} {z : Fin l → ℤ} {C : ℕ} {F G : Fin l → Maps d}
    (h : ∀ n, Fills (∑ j, z j • M.torus (F j n) (G j n)) k w C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ArrFills (∑ j, z j • arrTorus (F j ∘ φ) (G j ∘ φ)) k w := by
  classical
  unfold Fills at h
  choose A B D' hb hw using h
  let labels : ℕ → (Fin l × Bool) ⊕ (Fin k × Bool × Bool) → D d × D d
    | n, .inl (j, false) => (F j n, G j n)
    | n, .inl (j, true) => (G j n, F j n)
    | n, .inr (i, false, false) => (B n i, D' n i)
    | n, .inr (i, false, true) => (A n i * B n i, D' n i)
    | n, .inr (i, true, false) => (A n i, B n i * D' n i)
    | n, .inr (i, true, true) => (A n i, B n i)
  obtain ⟨φ, hφ, R, hR⟩ := relabel labels
  let a : Fin k → Maps d := fun i n => A (φ n) i
  let b : Fin k → Maps d := fun i n => B (φ n) i
  let c : Fin k → Maps d := fun i n => D' (φ n) i
  refine ⟨φ, hφ, a, b, c, fun i => ⟨uniform_of_ctrl (C:=C) (fun n => (hb (φ n) i).1),
    uniform_of_ctrl (C:=C) (fun n => (hb (φ n) i).2.1),
    uniform_of_ctrl (C:=C) (fun n => (hb (φ n) i).2.2)⟩, ?_⟩
  have hFG (j) : R (F j (φ 0), G j (φ 0)) = (F j ∘ φ, G j ∘ φ) :=
    hR (.inl (j, false))
  have hGF (j) : R (G j (φ 0), F j (φ 0)) = (G j ∘ φ, F j ∘ φ) :=
    hR (.inl (j, true))
  have h₀ (i) : R (B (φ 0) i, D' (φ 0) i) = (b i, c i) := hR (.inr (i,false,false))
  have h₁ (i) : R (A (φ 0) i * B (φ 0) i, D' (φ 0) i) = (a i * b i, c i) :=
    hR (.inr (i,false,true))
  have h₂ (i) : R (A (φ 0) i, B (φ 0) i * D' (φ 0) i) = (a i, b i * c i) :=
    hR (.inr (i,true,false))
  have h₃ (i) : R (A (φ 0) i, B (φ 0) i) = (a i, b i) := hR (.inr (i,true,true))
  have lhs : Finsupp.mapDomain R (∑ j, z j • M.torus (F j (φ 0)) (G j (φ 0))) =
      ∑ j, z j • arrTorus (F j ∘ φ) (G j ∘ φ) := by
    rw [Finsupp.mapDomain_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [M.torus, M.edge, arrTorus, arrEdge, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hFG j, hGF j]
  rw [← lhs, hw (φ 0)]
  simp only [M.bd, M.edge, arrBd, arrEdge, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, h₀, h₁, h₂, h₃]

end HTFamily.Many
