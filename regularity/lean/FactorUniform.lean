import FactorResult

/-!
# Uniform quantifiers for the small commutator lemma

Parameters controlling the analytic estimates are fixed before the target
or smoothing scale. The first entries may depend on the smoothing scale.
There is one choice of all second entries for every eligible order.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Set Word
open scoped commutatorElement

variable {G : Type*} [Group G]

lemma empty_right_word (l : List G) : word (l.map (fun A => (A, (1:G)))) = 1 := by
  induction l with
  | nil => rfl
  | cons A l ih => simp [word, ih, commutatorElement_def]

lemma fixed_length (A : List G) : (Word.fixed A).length = 2*A.length := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    change (x⁻¹ :: x :: Word.fixed t).length = _
    simp only [List.length_cons, ih]
    omega

/-- Uniform data on scales. The choice of s can use threshold_exists. -/
structure Schedule where
  n : ℕ
  s : ℕ
  C : ℝ
  P : ℝ
  c₀ : ℝ
  δ₀ : ℝ
  K : ℕ → ℝ
  L : ℕ → ℝ
  low : ℕ
  patches : ℕ
  hc : 0 ≤ C
  hp : 0 < P
  input : 0 < c₀
  radius : 0 < δ₀
  hk : ∀ i, 1 ≤ K i
  hl : ∀ i, 1 ≤ L i
  order : 3 ≤ s
  large : 4*(C + (1+(n:ℝ)/2)/2 + 6) ≤ (s:ℝ)

namespace Schedule
variable (u : Schedule)

def c := min u.c₀ (1/(u.P*u.K 0))
def threshold (i : ℕ) := 1/(4*u.K i^2)
def star := min u.δ₀ (min (1/6) (min (1/(1+8*u.C)) (u.threshold 0)))
def cut (i : ℕ) := min u.star (u.threshold i)
def bound (i : ℕ) := u.L i * (1 + cost (u.L i) u.patches) * u.K i

lemma c_pos : 0 < u.c := by
  have hk := zero_lt_one.trans_le (u.hk 0)
  exact lt_min u.input (by have := u.hp; positivity)

lemma threshold_pos (i : ℕ) : 0 < u.threshold i := by
  have hk := zero_lt_one.trans_le (u.hk i)
  unfold threshold
  positivity

lemma star_pos : 0 < u.star := by
  have := u.hc
  exact lt_min u.radius (lt_min (by norm_num) (lt_min (by positivity) (u.threshold_pos 0)))

lemma cut_pos (i : ℕ) : 0 < u.cut i := lt_min u.star_pos (u.threshold_pos i)

lemma cut_zero : u.cut 0 = u.star :=
  min_eq_left ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))

lemma L_le (i : ℕ) : u.L i ≤ u.bound i := by
  have h := zero_le_one.trans (u.hl i)
  have hc := cost_nn (u.hl i) u.patches
  exact (le_mul_of_one_le_right h (le_add_of_nonneg_right hc)).trans
    (le_mul_of_one_le_right (by positivity) (u.hk i))

lemma bound_pos (i : ℕ) : 0 < u.bound i :=
  (zero_lt_one.trans_le (u.hl i)).trans_le (u.L_le i)

def scale {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ u.star) : Scale where
  n := u.n
  s := u.s
  C := u.C
  δ := δ
  hc := u.hc
  hd := hd
  hd' := (hd'.trans (min_le_right ..)).trans (min_le_left ..)
  small := by
    have h1 : δ ≤ 1/(1+8*u.C) := hd'.trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
    have hh := (le_div_iff₀ (by have := u.hc; positivity : 0 < 1+8*u.C)).mp h1
    linarith
  order := u.order
  large := u.large

lemma eligible {δ : ℝ} {i : ℕ} (h : δ ≤ u.cut i) : 4*u.K i^2*δ ≤ 1 := by
  have hk := zero_lt_one.trans_le (u.hk i)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 4*u.K i^2)).mp (h.trans (min_le_right ..))

end Schedule

namespace Jets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
  [∀ k, FiniteDimensional ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}
  {q : ℕ → Seminorm ℝ (sections D B)}

/-- Uniform availability of the *one-step* estimates and the finite
low word and patches, before taking fixed points. -/
def Available (u : Schedule) (q : ℕ → Seminorm ℝ (sections D B))
    (N : ℕ → G → ℝ) (S : Set G) : Prop :=
  ∀ a : Scale, a.n = u.n → a.s = u.s → a.C = u.C → a.δ ≤ u.δ₀ →
    ∃ left affine : List G, left.length = u.low ∧ affine.length = u.patches ∧
      ∀ Y ∈ S, N 0 Y ≤ u.c₀ * a.δ^17 →
        ∃ (F : sections D B → sections D B) (b : Bounds a q F) (W : Implementation b Y N),
          b.K = u.K ∧ b.Y = (fun i => N i Y) ∧ b.β = a.δ^16/u.P ∧
          W.L = u.L ∧ W.first = left ∧ W.affine = affine ∧
          ContinuousOn F {h | q 0 h ≤ b.β}

/-- The quantifier order of the lemma. The same first entries work for
all targets, all eligible order bounds hold on a single word, and the
identity target admits all second entries equal to one. -/
theorem uniform_small_commutators (u : Schedule) {N : ℕ → G → ℝ} {S : Set G}
    (h1 : (1:G) ∈ S) (hN : ∀ i, N i 1 = 0)
    (hq : ∀ i, Continuous (q i))
    (hemb : ∀ k, ∃ (i : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h : sections D B) x, ‖h.val k x‖ ≤ C * q i h)
    (data : Available u q N S) :
    0 < u.c ∧ 0 < u.star ∧ u.cut 0 = u.star ∧ (∀ i, 0 < u.cut i ∧ 0 < u.bound i) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ u.star → ∃ left : List G,
      left.length = u.low + 2*u.patches ∧
      (∀ A ∈ left, ∀ i, N i A ≤ u.bound i * δ) ∧
      ∀ Y ∈ S, N 0 Y ≤ u.c * δ^17 → ∃ l : List (G × G),
        word l = Y ∧ l.map Prod.fst = left ∧
        (Y = 1 → ∀ z ∈ l, z.2 = 1) ∧
        ∀ z ∈ l, ∀ i, δ ≤ u.cut i → N i z.2 ≤ u.bound i * N i Y / δ^8 := by
  refine ⟨u.c_pos, u.star_pos, u.cut_zero, fun i => ⟨u.cut_pos i, u.bound_pos i⟩, ?_⟩
  intro δ hd hd'
  let a := u.scale hd hd'
  obtain ⟨L,A,hL,hA,h⟩ := data a rfl rfl rfl (hd'.trans (min_le_left ..))
  have hsmall : N 0 1 ≤ u.c₀ * a.δ^17 := by
    rw [hN]; exact mul_nonneg u.input.le (pow_nonneg a.hd.le _)
  obtain ⟨_,_,W₀,_,_,_,hl₀,hf₀,ha₀,_⟩ := h 1 h1 hsmall
  refine ⟨L ++ Word.fixed A, ?_, ?_, ?_⟩
  · rw [List.length_append, fixed_length, hA, hL]
  · intro g hg i
    have hmem : g ∈ W₀.entries := by rwa [Implementation.entries, hf₀, ha₀]
    have hh := W₀.first_bound i g hmem
    rw [hl₀] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (u.L_le i) hd.le)
  intro Y hY hlow
  by_cases he : Y = 1
  · subst Y
    refine ⟨(L ++ Word.fixed A).map (fun x => (x, (1:G))), empty_right_word _,
      by simp [Function.comp_def], ?_, ?_⟩
    · intro _ z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      rfl
    · intro z hz i _
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      simp [hN]
  have hreq := hlow.trans (mul_le_mul_of_nonneg_right
    (show u.c ≤ u.c₀ from min_le_left ..) (pow_nonneg hd.le _))
  obtain ⟨F,b,W,hK,hN',hβ,hL',hf,ha,ht⟩ := h Y hY hreq
  have hel (i : ℕ) (hi : δ ≤ u.cut i) : b.eligible i := by
    rw [Bounds.eligible, hK]
    exact u.eligible hi
  have hy : b.Y 0 ≤ 1/(u.P*b.K 0) * a.δ^17 := by
    rw [hN', hK]
    exact hlow.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_nonneg hd.le _))
  obtain ⟨x,_,_,_,hw,hm,_,hr⟩ := small_commutators b W (hel 0 (u.cut_zero.symm ▸ hd'))
    u.hp hβ hy hq hemb ht
  rw [Implementation.entries,hf,ha] at hm
  refine ⟨W.factors x, hw, hm, fun he' => (he he').elim, ?_⟩
  intro z hz i hi
  have hh := (hr z hz i).2 (hel i hi)
  rw [Implementation.constant,hL',ha,hA,hK,hN'] at hh
  exact hh

end Jets
end HaefligerThurston.Factor
