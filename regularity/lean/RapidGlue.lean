import RapidSelect

/-! Gluing the recipes for bounded supports by selection of the
smallest integer radius. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation
open Filter Metric Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finite_series {x : ℕ → ℕ → Diff E} (h : ∀ n, Sequences (x n)) (N : ℕ) :
    ∃ r, (∀ k ≤ N, ∀ i, Inside (x k i).val r) := by
  induction N with
  | zero =>
    obtain ⟨r,hr⟩ := (h 0).2
    exact ⟨r,fun k hk => (show k = 0 by omega).symm ▸ hr⟩
  | succ N ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := (h (N+1)).2
    refine ⟨max r s,fun k hk i => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with e|rfl
    · exact (hr _ (by omega) i).enlarge (le_max_left _ _)
    · exact (hs i).enlarge (le_max_right _ _)

lemma finite_rates {a : ℕ → ℕ → ℝ} (h : ∀ n, Rates.Rapid wt (a n))
    (p : ∀ n i, 0 ≤ a n i) (N : ℕ) :
    ∃ b : ℕ → ℝ, Rates.Rapid wt b ∧ ∀ n ≤ N, ∀ i, a n i ≤ b i := by
  induction N with
  | zero =>
    exact ⟨_,h 0,fun n hn i => by rw [show n=0 by omega]⟩
  | succ N ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨_,rate_add hb (h (N+1)),fun n hn i => ?_⟩
    rcases Nat.lt_or_eq_of_le hn with t|rfl
    · exact (e n (by omega) i).trans (le_add_of_nonneg_right (p _ _))
    · exact le_add_of_nonneg_left ((p 0 i).trans (e 0 (Nat.zero_le _) i))

lemma radius_exists (g : Diff E) : ∃ n : ℕ, Inside g.val n := by
  obtain ⟨r,hr⟩ := support g
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact ⟨n,hr.enlarge hn⟩

open scoped Classical in
def radius (g : Diff E) : ℕ := Nat.find (radius_exists g)

lemma radius_fit (g : Diff E) : Inside g.val (radius g) := by
  classical
  exact Nat.find_spec (radius_exists g)

lemma radius_le {g : Diff E} {b : ℕ} (h : Inside g.val b) : radius g ≤ b := by
  classical
  exact Nat.find_min' (radius_exists g) h

lemma radius_bound {u : ℕ → Diff E} (h : Sequences u) : ∃ b : ℕ, ∀ i, radius (u i) ≤ b := by
  obtain ⟨r,hr⟩ := h.2
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact ⟨n,fun i => radius_le ((hr i).enlarge hn)⟩

variable [ProperSpace E]

lemma series_select {x : ℕ → ℕ → Diff E} (h : ∀ n, Sequences (x n))
    {k : ℕ → ℕ} {N : ℕ} (hk : ∀ i, k i ≤ N) : Sequences (fun i => x (k i) i) := by
  obtain ⟨r,hr⟩ := finite_series h N
  refine Decays.sequence (gauge_sub.mpr ?_) (fun i => hr _ (hk i) i)
  intro n
  obtain ⟨b,hb,u⟩ := finite_rates (a:=fun j i => gauge (x j i) n)
    (fun j => gauge_sub.mp (h j).1.1 _) (fun _ _ => gauge_nn _ _) N
  exact hb.smaller (fun i => u _ (hk i) i)

end HaefligerThurston.Rapid
