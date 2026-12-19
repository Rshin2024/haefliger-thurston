import HigherRealTorusSmooth

/-!
# Simultaneous choice of all one-pass constants

The filter packages finitely many eventual tests. Its basic sets place
lower bounds on the two integer accuracies and high price, a pointwise
lower bound on the fixed price function, and an upper bound on scale.
Taking an intersection never changes the input exponent.
-/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter

structure Env where
  k : ℕ
  Q : ℕ
  C : ℕ
  r₀ : ℕ
  K : ℕ → ℝ
  M : ℕ → ℝ
  σ : ℝ
  Kn : ∀ r, 1 ≤ K r
  Mn : ∀ r, 1 ≤ M r
  pos : 0 < σ
  unit : σ ≤ 1

structure Demand where
  k : ℕ := 0
  Q : ℕ := 0
  C : ℕ := 0
  r : ℕ := 0
  K : ℕ → ℝ := fun _ => 1
  δ : ℝ := 1
  pos : 0 < δ := by norm_num

structure Meets (u : Demand) (e : Env) : Prop where
  k : u.k ≤ e.k
  Q : u.Q ≤ e.Q
  C : u.C ≤ e.C
  r : u.r ≤ e.r₀
  K : ∀ i, u.K i ≤ e.K i
  δ : e.σ ≤ u.δ

def request : Filter Env where
  sets := {s | ∃ u, ∀ e, Meets u e → e ∈ s}
  univ_sets := ⟨{},fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨u,h⟩ e
    exact ⟨u,fun a ha => e (h a ha)⟩
  inter_sets := by
    rintro s t ⟨u,h⟩ ⟨v,k⟩
    refine ⟨⟨max u.k v.k,max u.Q v.Q,max u.C v.C,max u.r v.r,
      fun i => max (u.K i) (v.K i),min u.δ v.δ,lt_min u.pos v.pos⟩,?_⟩
    intro e he
    exact ⟨h _ ⟨(max_le_iff.mp he.k).1,(max_le_iff.mp he.Q).1,(max_le_iff.mp he.C).1,
      (max_le_iff.mp he.r).1,fun i => (max_le_iff.mp (he.K i)).1,(le_min_iff.mp he.δ).1⟩,
      k _ ⟨(max_le_iff.mp he.k).2,(max_le_iff.mp he.Q).2,(max_le_iff.mp he.C).2,
        (max_le_iff.mp he.r).2,fun i => (max_le_iff.mp (he.K i)).2,(le_min_iff.mp he.δ).2⟩⟩

class Scene (Ω : Type) where
  env : Ω → Env

variable {Ω : Type} [Scene Ω]

def stage : Filter Ω := Filter.comap Scene.env request

def σ (x : Ω) := (Scene.env x).σ

lemma positive (x : Ω) : 0 < σ x := (Scene.env x).pos
lemma unit (x : Ω) : σ x ≤ 1 := (Scene.env x).unit

def clock (x : Ω) : Width.Param :=
  ⟨σ x ^ 2,pow_pos (positive x) 2,pow_le_one₀ (positive x).le (unit x)⟩

lemma clock_le (x : Ω) : (clock x).val ≤ σ x :=
  pow_le_of_le_one (positive x).le (unit x) (by omega : 2 ≠ 0)

lemma meet (u : Demand) : ∀ᶠ x : Ω in stage, Meets u (Scene.env x) :=
  tendsto_comap.eventually (show ∀ᶠ e in request, Meets u e from ⟨u,fun _ h => h⟩)

lemma small_scale {δ : ℝ} (h : 0 < δ) : ∀ᶠ x : Ω in stage, σ x ≤ δ :=
  (meet (Ω:=Ω) {δ:=δ,pos:=h}).mono (fun _ hx => hx.δ)

lemma small_clock {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ x : Ω in stage, (clock x).val ≤ δ :=
  (small_scale h).mono (fun x hx => (clock_le x).trans hx)

lemma pay {i j : ℕ} (h : i < j) (A : ℝ) :
    ∀ᶠ x : Ω in stage, σ x ^ j * A ≤ σ x ^ i := by
  filter_upwards [small_scale (Ω:=Ω) (show 0 < (|A|+1)⁻¹ by positivity)] with x hx
  have hx' := positive x
  rw [← one_div,le_div_iff₀ (by positivity : (0:ℝ) < |A|+1)] at hx
  have ha : σ x * |A| ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx'.le).trans
      hx
  calc
    _ ≤ σ x ^ j * |A| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ σ x ^ (i+1) * |A| := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hx'.le (unit x) h) (abs_nonneg _)
    _ ≤ _ := by rw [pow_succ,mul_assoc];exact mul_le_of_le_one_right (by positivity) ha

lemma tiny {i : ℕ} (h : 0 < i) (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : Ω in stage, σ x ^ i * A ≤ δ := by
  filter_upwards [pay (Ω:=Ω) h (A/δ)] with x hx
  rwa [pow_zero,← mul_div_assoc,div_le_one hd] at hx

lemma pay_clock {n i : ℕ} (h : i < 2*n) (A : ℝ) :
    ∀ᶠ x : Ω in stage, (clock x).val ^ n * A ≤ σ x ^ i := by
  filter_upwards [pay (Ω:=Ω) h A] with x hx
  rwa [pow_mul] at hx

end HaefligerThurston.TorusCalc
