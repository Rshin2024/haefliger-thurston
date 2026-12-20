import Family.MPatch

/-!
# Isolating a variable probe in one slot

The earlier choices remain fixed. The empty slots to the right grow in
number, so the displacement and inverse bounds of the final part vanish.
-/
noncomputable section
namespace HTFamily.M
open Equiv Metric Filter Critical.Shift
open scoped Topology ContDiff

variable {d : ℕ} {δ : ℝ} {L : Layout d δ} {a : Code} {N : ℕ} {c : ℕ → Code}

lemma Tracks.center (h : Tracks a N c) (n : ℕ) : c n N = n+1 := by
  rw [h n N (by omega)]
  simp [probe]

lemma Tracks.head (h : Tracks a N c) (n : ℕ) {i : ℕ} (hi : i < N) :
    c n i = a i := by
  rw [h n i (by omega)]
  simp [probe,hi]

lemma Tracks.empty (h : Tracks a N c) (n j : ℕ)
    (hj : j < n) : after (c n) N j = 0 := by
  by_cases hNj : N < j
  · simp only [after,hNj,↓reduceIte]
    rw [h n j (by omega)]
    simp [probe,not_lt.mpr hNj.le,hNj.ne']
  simp [after,hNj]

namespace Tests
variable [NeZero d] (A : Tests L)

lemma fixed_before (a : Code) {i : ℕ} (hi : N ≤ i) {x : E d} (hx : x ∈ L.s i) :
    A.patch (before a N) x = x := by
  rw [A.inside _ i hx]
  simp [before,not_lt.mpr hi,pick]

lemma fixed_after (a : Code) {i : ℕ} (hi : i ≤ N) {x : E d} (hx : x ∈ L.s i) :
    A.patch (after a N) x = x := by
  rw [A.inside _ i hx]
  simp [after,not_lt.mpr hi,pick]

omit [NeZero d] in
lemma center_supp (N n : ℕ) : Supported (L.s N) (A.f N n) :=
  A.supp N (n+1)

lemma earlier_sep (a : Code) (N n : ℕ) (x : E d) :
    A.patch (before a N) x = x ∨ A.f N n x = x := by
  by_cases hx : x ∈ L.s N
  · exact Or.inl (A.fixed_before _ le_rfl hx)
  exact Or.inr (A.center_supp N n x hx)


lemma later_sep (a b : Code) (N n : ℕ) (x : E d) :
    A.patch (after b N) x = x ∨ (A.patch (before a N) * A.f N n) x = x := by
  by_cases h : ∃ j, x ∈ L.s j
  · obtain ⟨j,hj⟩ := h
    rcases le_or_gt j N with hjN|hNj
    · exact Or.inl (A.fixed_after _ hjN hj)
    right
    have hn : x ∉ L.s N := Set.disjoint_left.mp (L.disjoint hNj.ne') hj
    rw [Perm.mul_apply,A.center_supp N n x hn]
    exact A.fixed_before _ hNj.le hj
  exact Or.inl (A.outside _ (not_exists.mp h))

lemma splice (h : Tracks a N c) (n : ℕ) :
    A.patch (c n) = A.patch (after (c n) N) * (A.patch (before a N) * A.f N n) := by
  apply Perm.ext
  intro x
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hx : x ∈ L.s N
  · have hfm := (A.center_supp N n).maps hx
    rw [A.fixed_before _ le_rfl hfm,A.fixed_after _ le_rfl hfm,A.inside _ N hx,h.center n]
    rfl
  rw [A.center_supp N n x hx]
  by_cases h' : ∃ j, x ∈ L.s j
  · obtain ⟨j,hj⟩ := h'
    have hne : j ≠ N := fun e => hx (e ▸ hj)
    rcases lt_or_gt_of_ne hne with hjN|hNj
    · rw [A.fixed_after _ hjN.le (A.stays _ j hj),A.inside _ j hj,A.inside _ j hj,
        h.head n hjN]
      simp [before,hjN]
    rw [A.fixed_before _ hNj.le hj,A.inside _ j hj,A.inside _ j hj]
    simp [after,hNj]
  have hn := not_exists.mp h'
  rw [A.outside _ hn,A.outside _ hn,A.outside _ hn]

theorem split (h : Tracks a N c) :
    ∃ (p : D d) (r : Maps d) (ε : ℕ → ℝ),
      CHead (fun n => A.patch (c n)) (A.f N) p r ε := by
  obtain ⟨v,ε,hε,hs,hb,h₀,h₁,_⟩ := HTNegative.M.tail_budget L.summ L.pos
  refine ⟨A.patch (before a N),fun n => A.patch (after (c n) N),ε,
    A.uniform_patch c,A.uniform N,A.uniform_patch (fun _ => before a N),
    A.uniform_patch (fun n => after (c n) N),A.splice h,
    A.earlier_sep a N,fun n => A.later_sep a (c n) N n,?_,hε⟩
  intro n
  exact (A.small_tail _ (h.empty n) _ (hs n) (h₀ n) (h₁ n)).mono le_rfl (hb n)

end Tests

lemma uniform_sub {F : Maps d} (h : uniformD F) (φ : ℕ → ℕ) :
    uniformD (F ∘ φ) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i => h (φ i)⟩

lemma head_sub {F f : Maps d} {p : D d} {r : Maps d} {ε : ℕ → ℝ} (h : CHead F f p r ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    CHead (F ∘ φ) (f ∘ φ) p (r ∘ φ) (ε ∘ φ) := by
  obtain ⟨hF,hf,hp,hr,he,hp',hr',ht,hε⟩ := h
  exact ⟨uniform_sub hF _,uniform_sub hf _,hp,uniform_sub hr _,
    fun n => he (φ n),fun n => hp' (φ n),fun n => hr' (φ n),
    fun n => ht (φ n),hε.comp hφ.tendsto_atTop⟩

end HTFamily.M

