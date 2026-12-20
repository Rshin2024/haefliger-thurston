import RapidRecipe

/-! A single recipe on small elements supplies the grid factorizations
in all two-shift boxes, with one fixed larger support for each source. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def applyGrid (f : Diff E → Diff E) (x : Grid (Diff E)) : Grid (Diff E) :=
  fun i j => f (x i j)

def truncate (N : ℕ) (x : Grid (Diff E)) := mask (rows (fun i => N ≤ i.1)) x

lemma truncate_value (N : ℕ) (x : Grid (Diff E)) (ν : ℕ) (hν : N ≤ ν) (r j : ℕ) :
    truncate N x (ν,r) j = x (ν,r) j := by simp [truncate,mask,rows,hν]

variable {R : ℝ} {x : Grid (Diff E)} {N : ℕ}

lemma apply_truncate {f : Diff E → Diff E}
    (d : Sequences (f ∘ entries x ∘ cell))
    (e : ∀ ν ≥ N, ∀ r j, Inside (f (x (ν,r) j)).val R) :
    truncate N (applyGrid f x) ∈ arrays (closedBall (0:E) R) := by
  have k : Both clock (entries (applyGrid f x)) := of_series_grid d
  let s := rows (fun i => N ≤ i.1)
  obtain ⟨b,hb⟩ := d.2
  have h : applyGrid f x ∈ arrays (closedBall (0:E) b) := by
    refine ⟨k,fun i => ?_⟩
    have t := Inside.fixes (u:=(f ∘ entries x ∘ cell) (index i)) (hb (index i))
    simp only [Function.comp_apply,cell_index] at t
    exact t
  refine ⟨(arrays_iff.mp (mask_mem h s)).1,?_⟩
  rintro ⟨ν,r,j⟩
  change Fixes _ (truncate N (applyGrid f x) (ν,r) j)
  by_cases hν : N ≤ ν
  · rw [truncate_value _ _ _ hν]
    exact Inside.fixes (e ν hν r j)
  · simp only [truncate,mask,rows,hν,↓reduceIte]
    exact fun _ _ => rfl

variable [ProperSpace E]

theorem factors_on_grid {w : Word (Diff E → Diff E)}
    (h : (scale E).Allowed w (entries x ∘ cell))
    (e : ∀ ν ≥ N, ∀ r j, Encloses w (x (ν,r) j) R) :
    ∃ a : Word (arrays (closedBall (0:E) R)), ∀ ν ≥ N, ∀ r j,
      (val a).val (ν,r) j = val (rowAt w (x (ν,r) j)) := by
  induction w with
  | nil => exact ⟨[],fun _ _ _ _ => rfl⟩
  | cons t w ih =>
    obtain ⟨a,ha⟩ := ih (fun _ he => h _ (List.mem_cons_of_mem _ he))
      (fun ν hν r j _ hy => e ν hν r j _ (List.mem_cons_of_mem _ hy))
    obtain ⟨hx,hy⟩ := h _ (List.mem_cons_self ..)
    have l := apply_truncate (x:=x) (f:=t.1) (N:=N) (R:=R) (scale_iff.mp hx)
      (fun ν hn r j => (e ν hn r j _ (List.mem_cons_self ..)).1)
    have m := apply_truncate (x:=x) (f:=t.2) (N:=N) (R:=R) (scale_iff.mp hy)
      (fun ν hn r j => (e ν hn r j _ (List.mem_cons_self ..)).2)
    refine ⟨(⟨_,l⟩,⟨_,m⟩)::a,fun ν hν r j => ?_⟩
    change ⁅truncate N (applyGrid t.1 x) (ν,r) j,truncate N (applyGrid t.2 x) (ν,r) j⁆ *
      (val a).val (ν,r) j = _
    rw [truncate_value _ _ _ hν,truncate_value _ _ _ hν,ha _ hν]
    rfl

theorem grid_factors (W : (scale E).Splitting) (b : ℕ) :
    ∃ R : ℕ, b ≤ R ∧ GridFactors (closedBall (0:E) b) (closedBall (0:E) R) := by
  obtain ⟨R,hR,m,he⟩ := uniform_enclosure W b
  obtain ⟨n,hn⟩ := W.valid b
  refine ⟨R,hR,fun x hx => ?_⟩
  have dx := series_grid hx
  have k (j : ℕ) : ∀ᶠ i in atTop, entries x (cell i) ∈ (scale E).U b j := by
    filter_upwards [dx.1.1.eventual j,dx.1.2.eventual j] with i hi hz
    exact ⟨((arrays_iff.mp hx).2 (cell i)).inside,hi,hz⟩
  obtain ⟨N,H⟩ := global_tail
    (P:=fun z => entries x z ∈ (scale E).U b m ∧ entries x z ∈ (scale E).U b n)
    ((k m).and (k n))
  obtain ⟨a,ha⟩ := factors_on_grid (x:=x) (N:=N) (W.preserves _ (scale_iff.mpr dx))
    (fun ν hν r j => he _ (H ν hν r j).1)
  exact ⟨a,N,fun ν hν r j => (ha ν hν r j).trans (hn _ (H ν hν r j).2)⟩

end HaefligerThurston.Rapid
