import RowsMax

/-! Every prefix is a legitimate array entry. Outside the row width
the entire product must be one in the raw group. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Assembly
open Filter Real
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {D : Set E} {w : Table (Diff E)}

theorem prefix_grid {Q : ℕ} (a : w.a ∈ arrays D) (b : w.b ∈ arrays D)
    (h : ∀ z : Cell, ¬ short Q z → entries w.u z = 1) : w.u ∈ arrays D := by
  have q : w.c ∈ arrays D := by
    rw [Table.c,commutatorElement_def]
    exact (arrays D).mul_mem ((arrays D).mul_mem ((arrays D).mul_mem a b)
      ((arrays D).inv_mem a)) ((arrays D).inv_mem b)
  obtain ⟨m,k⟩ := arrays_iff.mp q
  refine ⟨Decays.both (gauge_sub.mpr ?_) clock_top,?_⟩
  · intro n
    obtain ⟨y,hy,py,v⟩ := running (gauge_sub.mp m.1 n) (fun _ => gauge_nn _ _) Q
    have s := price_rapid hy py n
    apply rate_of_eventual s
    filter_upwards [rate_little clock_top s zero_lt_one] with z hz
    by_cases e : short Q z
    · exact run_bound n _ (py z) (w.c (z.1,z.2.1)) (fun j hj =>
        v z e j (Nat.le_of_lt_succ hj)) hz
    · rw [h z e,gauge_one]
      exact mul_nonneg (mul_nonneg (by positivity) (price_pos n).le) (py z)
  · intro z
    exact run_fixed (f:=w.c (z.1,z.2.1)) (fun j => k (z.1,z.2.1,j)) _

variable {G : Type} [Group G]

def tabulate (p : Row → Word G) : Table G where
  a i j := (entry (p i) j).1
  b i j := (entry (p i) j).2

lemma tab_pair (p : Row → Word G) (i : Row) (j : ℕ) :
    (tabulate p).pair i j = entry (p i) j := rfl

lemma tab_run (p : Row → Word G) (i : Row) {j : ℕ} (e : (p i).length ≤ j) :
    run ((tabulate p).c i) j = val (p i) := val_padded _ _ e

theorem tab_prefix {p : Row → Word (Diff E)} {Q : ℕ}
    (a : (tabulate p).a ∈ arrays D) (b : (tabulate p).b ∈ arrays D)
    (h : ∀ i, (p i).length ≤ Q*(i.2+1)) (z : ∀ i, val (p i) = 1) :
    (tabulate p).u ∈ arrays D := by
  apply prefix_grid (Q:=Q) a b
  rintro ⟨ν,r,j⟩ k
  change ¬j ≤ Q*(r+1) at k
  exact (tab_run p (ν,r) ((h _).trans (show Q*(r+1) ≤ j+1 by omega))).trans (z _)

end HaefligerThurston.Rows
