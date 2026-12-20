import AnyPrefixAdmitted
/-!
# Simultaneous prefix bounds for a complete principal row

There is one low clock condition for all the indices and all the rows.
The unbounded high Sobolev data enter only through the actual row height.
-/
noncomputable section
namespace HaefligerThurston.DimPrefix

variable {dim : ℕ}

open Summation Hopf.Rewrite Post Post.Dimension
open HaefligerThurston.Prefix Rapid Tame RowRate Factor.Concrete MeasureTheory

variable (μ : Measure (HaefligerThurston.DimSpace dim)) [μ.IsAddHaarMeasure]
    (B : Book) (m nMin L : ℕ)

/-- The bound also applies to shorter principal rows. -/
theorem bounds_le (hmin : core (Fin (dim+2)) ≤ nMin) (hL : core (Fin (dim+2)) ≤ L) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ F : ℕ → ℝ, (∀ n, 1 ≤ F n) ∧
    ∀ (i : ℕ) (σ : ℝ), 0 < σ → σ * D^(i+1) ≤ 1 →
    ∀ l : Word (HaefligerThurston.DimGroup dim), l.length ≤ Rows.length B m i →
      RowIn (fun g => Inside g.val (stageRadius i).val ∧ gauge g L ≤ σ^24) l →
      let M := fun n => F n^(i+1) * height μ n l
      RowIn (Admitted μ nMin L i σ M) l ∧
        Rows.Follows (calls (Ready μ nMin L i σ M)) 1 l := by
  obtain ⟨c⟩ := calculus_exists μ
  obtain ⟨H,hH,hg⟩ := sob_of_gauge μ (core (Fin (dim+2)))
  let d := depth B m
  refine ⟨threshold c d L H,threshold_ge ..,upper c d,upper_ge c d,?_⟩
  intro i σ hs ht l he hl
  let A := fun g : (HaefligerThurston.DimGroup dim) => (Inside g.val (stageRadius i).val ∧ gauge g L ≤ σ^24) ∧
    ∀ n, sob μ n g ≤ height μ n l
  have hw : RowIn A l := by
    intro p hp
    exact ⟨⟨(hl p hp).1,fun n => (row_sob μ n l p hp).1⟩,
      ⟨(hl p hp).2,fun n => (row_sob μ n l p hp).2⟩⟩
  have hk : 4*l.length+1 ≤ 2^(d*(i+1)) :=
    (Nat.succ_le_succ (Nat.mul_le_mul_left 4 he)).trans (count B m i)
  apply follow hw
  intro g hu
  exact bounded_admitted c hmin hL hH hg hs ht hk hu
    (fun _ h => h.1.1) (fun _ h => h.1.2) (fun n => (height_pos μ n l).le) (fun _ h => h.2)

/-- Entry point at the exact scheduled length. -/
theorem bounds (hmin : core (Fin (dim+2)) ≤ nMin) (hL : core (Fin (dim+2)) ≤ L) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ F : ℕ → ℝ, (∀ n, 1 ≤ F n) ∧
    ∀ (i : ℕ) (σ : ℝ), 0 < σ → σ * D^(i+1) ≤ 1 →
    ∀ l : Word (HaefligerThurston.DimGroup dim), l.length = Rows.length B m i →
      RowIn (fun g => Inside g.val (stageRadius i).val ∧ gauge g L ≤ σ^24) l →
      let M := fun n => F n^(i+1) * height μ n l
      RowIn (Admitted μ nMin L i σ M) l ∧
        Rows.Follows (calls (Ready μ nMin L i σ M)) 1 l := by
  obtain ⟨D,hD,F,hF,h⟩ := bounds_le μ B m nMin L hmin hL
  exact ⟨D,hD,F,hF,fun i σ hs ht l he => h i σ hs ht l he.le⟩

end HaefligerThurston.DimPrefix
