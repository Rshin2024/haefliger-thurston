import WeightedCEWindow

/-!
# Fixed-width loss calculus for positive CE chains

A map compatible with every interval [a,a+W) → [b,b+W) specializes
to the same positive contraction at arbitrary precision. This condition
follows from the weighted partition law and is stable under composition.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a b c : ℤ} {n p : ℕ} {H F : E L →ₗ[ℚ] E L}

/-- A single homogeneous operator, compatible with all positive cutoffs
of the same width. The offset is the change in the lower exponent. -/
structure Window (G : Grading L) (a b : ℤ) (n : ℕ) (H : E L →ₗ[ℚ] E L) : Prop where
  maps : ∀ k ≤ n, ∀ z ∈ W (G.lower a) k, H z ∈ W (G.lower b) (k+1)
  desc : ∀ k ≤ n, ∀ z ∈ W (G.lower a) k, ∀ w : ℤ,
      G.cut (b+w) (H (G.cut (a+w) z)) = G.cut (b+w) (H z)

namespace Window

lemma from_pattern {C : ℤ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hab : (C+1)*b ≤ a)
    (h0 : H 1 = 0) (h : ∀ k, 1 ≤ k → k ≤ n → Pattern G G b C k H) : Window G a b n H := by
  constructor
  · intro k hk z hz
    cases k with
    | zero =>
      rw [W_zero] at hz
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hz
      rw [Algebra.algebraMap_eq_smul_one,map_smul,h0,smul_zero]
      exact Submodule.zero_mem _
    | succ k => exact pos_lower (pattern_pos (h _ (by omega) hk) hb hC hab (lower_pos hz))
  · intro k hk z hz w
    cases k with
    | zero =>
      rw [W_zero] at hz
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hz
      simp [cut]
    | succ k =>
      have ha := (mul_nonneg (by omega : 0 ≤ C+1) hb).trans hab
      refine pattern_descends (h _ (by omega) hk) ha hb ?_ (lower_pos hz)
      rw [add_mul,one_mul,mul_comm C b] at hab
      omega

lemma source (h : Window G a b n H) (le : a ≤ c) : Window G c b n H := by
  constructor
  · intro k hk z hz; exact h.maps k hk _ (W_mono (lower_mono le) hz)
  · intro k hk z hz w
    have small := W_mono (lower_mono le) hz
    rw [← h.desc k hk _ (cut_lower (c+w) small) w,
      cut_comp (by omega : a+w ≤ c+w) (lower_pos small),h.desc k hk _ small]

lemma target (h : Window G a b n H) (le : c ≤ b) : Window G a c n H := by
  constructor
  · intro k hk z hz; exact W_mono (lower_mono le) (h.maps k hk _ hz)
  · intro k hk z hz w
    have q := congrArg (G.cut (c+w)) (h.desc k hk _ hz w)
    rw [cut_comp (by omega : c+w ≤ b+w) (lower_pos (h.maps k hk _ (cut_lower _ hz))),
      cut_comp (by omega : c+w ≤ b+w) (lower_pos (h.maps k hk _ hz))] at q
    exact q

lemma add (h : Window G a b n H) (f : Window G a b n F) : Window G a b n (H+F) := by
  constructor
  · intro k hk z hz; exact Submodule.add_mem _ (h.maps k hk _ hz) (f.maps k hk _ hz)
  · intro k hk z hz w
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,h.desc k hk _ hz,f.desc k hk _ hz]

lemma sub (h : Window G a b n H) (f : Window G a b n F) : Window G a b n (H-F) := by
  constructor
  · intro k hk z hz; exact Submodule.sub_mem _ (h.maps k hk _ hz) (f.maps k hk _ hz)
  · intro k hk z hz w
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,h.desc k hk _ hz,f.desc k hk _ hz]

lemma zero : Window G a b n 0 := by
  constructor
  · intro k hk z hz; exact Submodule.zero_mem _
  · intro k hk z hz w; simp

lemma restrict (h : Window G a b n H) (hp : p ≤ n) : Window G a b p H :=
  ⟨fun k hk => h.maps k (hk.trans hp),fun k hk => h.desc k (hk.trans hp)⟩

/-- The degree p+1 step can be overwritten without disturbing smaller
degrees. -/
lemma extend (h : Window G a b p H)
    (m : ∀ z ∈ W (G.lower a) (p+1), F z ∈ W (G.lower b) (p+2))
    (dsc : ∀ z ∈ W (G.lower a) (p+1), ∀ w,
      G.cut (b+w) (F (G.cut (a+w) z)) = G.cut (b+w) (F z)) :
    Window G a b (p+1) (overwrite (p+1) H F) := by
  constructor
  · intro k hk z hz
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · rw [overwrite_on H F (W_mono le_top hz)]; exact m z hz
    · rw [overwrite_off H F (W_mono le_top hz) (by omega)]
      exact h.maps k (by omega) _ hz
  · intro k hk z hz w
    have cut := W_mono le_top (cut_lower (a+w) hz)
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · rw [overwrite_on H F cut,overwrite_on H F (W_mono le_top hz)]
      exact dsc z hz w
    · rw [overwrite_off H F cut (by omega),overwrite_off H F (W_mono le_top hz) (by omega)]
      exact h.desc k (by omega) _ hz w

end Window
end
end HaefligerThurston.WeightedCE.Grading
