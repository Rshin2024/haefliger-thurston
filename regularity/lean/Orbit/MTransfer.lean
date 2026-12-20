import Orbit.MDefs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Transfer of a finite integral relation to sequences

Track the equality pattern of the entire degree-p words. On a common
subsequence it is constant for every permutation and every filling face.
Relabeling one coordinate's free chain then gives a sequence-valued relation.
-/

noncomputable section
namespace HTOrbit.M
open Equiv Filter

variable {d : Shape}

private theorem relabel {ι : Type} [Finite ι] (labels : ℕ → ι → Fin d.p → D d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : (Fin d.p → D d) → Fin d.p → Maps d,
      ∀ j, R (labels (φ 0) j) = fun i n => labels (φ n) j i := by
  classical
  let mask : ℕ → ι → ι → Prop := fun n i j => labels n i = labels n j
  have hf : ∃ᶠ n in atTop, ∃ c, mask n = c :=
    (Eventually.of_forall fun n => ⟨mask n, rfl⟩).frequently
  obtain ⟨c, hc⟩ := frequently_exists.mp hf
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop hc
  let seq : ι → Fin d.p → Maps d := fun j i n => labels (φ n) j i
  have he : seq.FactorsThrough (labels (φ 0)) := by
    intro i j hij
    funext r n
    have e : labels (φ n) i = labels (φ n) j :=
      (congrFun (congrFun ((hm 0).trans (hm n).symm) i) j).mp hij
    exact congrFun e r
  exact ⟨φ, hφ, Function.extend (labels (φ 0)) seq (fun _ => 1), he.extend_apply _⟩

private lemma uniform_of_ctrl {C : ℕ} {f : Maps d} (h : ∀ n, ctrl C (f n)) :
    uniformD f := by
  have hC : (C : ℝ) ≤ max (C : ℝ) 1 := le_max_left _ _
  exact ⟨max (C : ℝ) 1, le_max_right _ _, fun n =>
    ⟨(h n).1.mono hC hC, (h n).2.mono hC hC⟩⟩

/-- A fixed filling shape of a linear combination of alternating tori
gives a filling over uniformly bounded sequences on one subsequence. -/
theorem transfer {d : Shape} {k l : ℕ} {w : Fin k → ℤ} {z : Fin l → ℤ}
    {C : ℕ} {F : Fin l → Fin d.p → Maps d}
    (h : ∀ n, Fills (d:=d) (∑ j, z j • torus (fun i => F j i n)) k w C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ArrFills (d:=d) (∑ j, z j • torus (fun i => F j i ∘ φ)) k w := by
  classical
  unfold Fills at h
  choose A hb hw using h
  let labels : ℕ → (Fin l × Perm (Fin d.p)) ⊕ (Fin k × Fin (d.p+2)) → Fin d.p → D d
    | n, .inl (j,σ) => (fun i => F j i n) ∘ σ
    | n, .inr (j,r) => face r (A n j)
  obtain ⟨φ, hφ, R, hR⟩ := relabel labels
  let a : Fin k → Fin (d.p+1) → Maps d := fun j i n => A (φ n) j i
  refine ⟨φ, hφ, a, fun j i => uniform_of_ctrl (C:=C) (fun n => hb (φ n) j i), ?_⟩
  have hp (j : Fin l) (σ : Perm (Fin d.p)) :
      R ((fun i => F j i (φ 0)) ∘ σ) = (fun i => F j i ∘ φ) ∘ σ :=
    hR (.inl (j,σ))
  have hf (j : Fin k) (r : Fin (d.p+2)) : R (face r (A (φ 0) j)) = face r (a j) := by
    refine (hR (.inr (j,r))).trans ?_
    funext i n
    change face r (A (φ n) j) i = face r (a j) i n
    unfold face
    split_ifs <;> rfl
  have e := congrArg (Finsupp.mapDomain R) (hw (φ 0))
  simpa only [torus, bd, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single, hp, hf] using e

end HTOrbit.M
