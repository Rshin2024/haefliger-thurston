import Family.AProjection

/-! The probe Gram identities determine the inner product on their closed span. -/
noncomputable section
namespace HTFamily.A

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite linear combination has a matching second combination that
pairs equally with every compatible pair of vectors. -/
private theorem gram_lift (P Q : ι → H)
    (hg : ∀ j k, inner ℝ (Q j) (Q k) = inner ℝ (P j) (P k))
    {a : H} (ha : a ∈ Submodule.span ℝ (Set.range P)) :
    ∃ b : H, (∀ j, inner ℝ a (P j) = inner ℝ b (Q j)) ∧
      ∀ x y : H, (∀ j, inner ℝ x (P j) = inner ℝ y (Q j)) →
        inner ℝ x a = inner ℝ y b := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨Q i, fun j => (hg i j).symm, fun _ _ h => h i⟩
  | zero =>
    exact ⟨0, fun _ => by simp, fun _ _ _ => by simp⟩
  | add a b _ _ ia ib =>
    obtain ⟨c, hc, ec⟩ := ia
    obtain ⟨d, hd, ed⟩ := ib
    refine ⟨c + d, ?_, ?_⟩
    · intro j
      rw [inner_add_left, inner_add_left, hc, hd]
    · intro x y h
      rw [inner_add_right, inner_add_right, ec x y h, ed x y h]
  | smul r a _ ia =>
    obtain ⟨b, hb, eb⟩ := ia
    refine ⟨r • b, ?_, ?_⟩
    · intro j
      rw [real_inner_smul_left, real_inner_smul_left, hb]
    · intro x y h
      rw [real_inner_smul_right, real_inner_smul_right, eb x y h]

/-- The inequality from the squared distance to a finite combination extends
to the closed span. No continuous choice of lifted vectors is needed. -/
private theorem gram_self_le (P Q : ι → H)
    (hg : ∀ j k, inner ℝ (Q j) (Q k) = inner ℝ (P j) (P k))
    {x u : H} (hx : x ∈ cyc P) (he : ∀ j, inner ℝ x (P j) = inner ℝ u (Q j)) :
    inner ℝ x x ≤ inner ℝ u u := by
  let D : Set H := {a | 2 * inner ℝ x a - inner ℝ a a ≤ inner ℝ u u}
  have hc : IsClosed D := isClosed_le
    ((continuous_const.mul (continuous_const.inner continuous_id)).sub
      (continuous_id.inner continuous_id)) continuous_const
  have hs : (Submodule.span ℝ (Set.range P) : Set H) ⊆ D := by
    intro a ha
    obtain ⟨b,hb,eq⟩ := gram_lift P Q hg ha
    change 2 * inner ℝ x a - inner ℝ a a ≤ inner ℝ u u
    rw [eq x u he, eq a b hb]
    have h : 0 ≤ inner ℝ (u - b) (u - b) := real_inner_self_nonneg
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u b] at h
    linarith
  have h : 2 * inner ℝ x x - inner ℝ x x ≤ inner ℝ u u := closure_minimal hs hc hx
  linarith

/-- Simultaneous transport of the coordinates in a spanning probe family
preserves inner products. Surjectivity gives the reverse norm inequality. -/
theorem cyc_invariant [CompleteSpace H] (P : ι → H) (ρ : ι → ι) (hs : Function.Surjective ρ)
    (hg : ∀ j k, inner ℝ (P (ρ j)) (P (ρ k)) = inner ℝ (P j) (P k))
    {x y u v : H} (hx : x ∈ cyc P) (hy : y ∈ cyc P) (hu : u ∈ cyc P) (hv : v ∈ cyc P)
    (h₁ : ∀ j, inner ℝ x (P j) = inner ℝ u (P (ρ j)))
    (h₂ : ∀ j, inner ℝ y (P j) = inner ℝ v (P (ρ j))) :
    inner ℝ x y = inner ℝ u v := by
  have eq (a b : H) (ha : a ∈ cyc P) (hb : b ∈ cyc P)
      (h : ∀ j, inner ℝ a (P j) = inner ℝ b (P (ρ j))) :
      inner ℝ a a = inner ℝ b b := by
    have hb' : b ∈ cyc (P ∘ ρ) := by
      rw [cyc, hs.range_comp P]
      exact hb
    exact le_antisymm (gram_self_le P (P ∘ ρ) hg ha h)
      (gram_self_le (P ∘ ρ) P (fun i j => (hg i j).symm) hb' (fun j => (h j).symm))
  have hxy := eq (x + y) (u + v) ((cyc P).add_mem hx hy) ((cyc P).add_mem hu hv)
    (fun j => by rw [inner_add_left, inner_add_left, h₁, h₂])
  simp only [inner_add_left, inner_add_right, eq x u hx hu h₁, eq y v hy hv h₂,
    real_inner_comm x y, real_inner_comm u v] at hxy
  linarith

end HTFamily.A
