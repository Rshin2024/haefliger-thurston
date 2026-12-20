import FiniteCritical.ControlWord
import FiniteCritical.WordDisplace

/-!
# Uniform choices and the sequence of actual half-size reductions

The starting proposition is formula (3) of the manuscript, with its
uniformity requirements. The fixed-first conclusion is the local theorem.
-/
noncomputable section
namespace Critical
open Equiv Metric

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def CanDisplace : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ R' : ℝ, R ≤ R' ∧ ∃ A : Perm E, Actor R' A ∧
    ∀ x y : Perm E, Shift.Supported (closedBall 0 R) x →
      Shift.Supported (closedBall 0 R) y → Commute (A * x⁻¹ * A⁻¹) y

def AdmissibleAt (r : ℕ) (R C : ℝ) (F : List (Perm E)) (m : ℕ) (ε : ℝ) :=
  Word.Rep (Small r R (C * ε)) F m

def FixedAt (r : ℕ) (R C : ℝ) (F : List (Perm E)) (ε : ℝ) :=
  Word.Fixed (Small r R (C * ε)) F

def Halves (r : ℕ) : Prop :=
  ∃ (R C d : ℝ) (F : List (Perm E)) (m : ℕ),
    1 ≤ R ∧ 1 ≤ C ∧ 0 < d ∧ (∀ x ∈ F, Actor R x) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ Y : Perm E, Small r 1 ε Y →
        ∃ Y' : Perm E, Small r 1 (ε/2) Y' ∧ AdmissibleAt E r R C F m ε (Y * Y'⁻¹)

def FixedHalf (r : ℕ) : Prop :=
  ∃ (R C d : ℝ) (F : List (Perm E)),
    1 ≤ R ∧ 1 ≤ C ∧ 0 < d ∧ (∀ x ∈ F, Actor R x) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ Y : Perm E, Small r 1 ε Y →
        ∃ Y' : Perm E, Small r 1 (ε/2) Y' ∧ FixedAt E r R C F ε (Y * Y'⁻¹)

def FixedLocal (r : ℕ) : Prop :=
  ∃ (R C d : ℝ) (F : List (Perm E)),
    1 ≤ R ∧ 1 ≤ C ∧ 0 < d ∧ (∀ x ∈ F, Actor R x) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ d → ∀ Y : Perm E, Small r 1 ε Y →
        FixedAt E r R C F ε Y

variable {E} {r : ℕ}

lemma Small.zero {R : ℝ} {Y : Perm E} (h : Small r R 0 Y) : Y = 1 := by
  apply Perm.ext
  intro x
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (h.size x).value)

lemma half_pos {ε : ℝ} (h : 0 < ε) (j : ℕ) : 0 < ε * (1/2:ℝ)^j := by positivity

lemma half_le {ε : ℝ} (h : 0 ≤ ε) (j : ℕ) : ε * (1/2:ℝ)^j ≤ ε :=
  mul_le_of_le_one_right h (pow_le_one₀ (by norm_num) (by norm_num))

lemma canDisplace [FiniteDimensional ℝ E] [Nontrivial E] : CanDisplace E := by
  intro R hR
  exact ⟨3*R+2,by linarith, Word.exists_displacer E R (by linarith)⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Fix all the first entries before choosing the input size and map. -/
theorem uniformize {R C : ℝ} {F : List (Perm E)} (hr : 1 ≤ R) (hc : 1 ≤ C)
    (ha : ∀ x ∈ F, Actor R x) (r m : ℕ) :
    ∃ (R' B d : ℝ) (D : List (Perm E)),
      1 ≤ R' ∧ 1 ≤ B ∧ 0 < d ∧ (∀ x ∈ D, Actor R' x) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ d → ∀ Y : Perm E, AdmissibleAt E r R C F m ε Y →
         FixedAt E r R' B D ε Y := by
  obtain ⟨R',hr',A,hA,move⟩ := canDisplace (E:=E) R hr
  have hF : ∀ x ∈ F, Actor R' x := fun x hx => (ha x hx).mono hr'
  obtain ⟨B,hb,k⟩ := moving_bound r A F hA hF hr'
  have cp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨R',B*C,1/C,Word.actors A F m, hr.trans hr', one_le_mul_of_one_le_of_one_le hb hc,
    by positivity,actors_valid _ _ _ hA hF,?_⟩
  intro ε he he' Y hy
  have cap : C*ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ cp).mp he'
  have v := Word.Rep.fixed hy A (fun x y hx hy => move x y hx.supp hy.supp)
  rw [FixedAt,mul_assoc]
  exact v.mono (k _ (mul_nonneg cp.le he) cap)

theorem Halves.fixed (h : Halves E r) : FixedHalf E r := by
  obtain ⟨R,C,d,F,m,hr,hc,hd,hF,k⟩ := h
  obtain ⟨S,B,e,D,hs,hb,he,hD,l⟩ := uniformize hr hc hF r m
  refine ⟨S,B,min d e,D,hs,hb,lt_min hd he,hD,?_⟩
  intro ε ha hε Y hy
  obtain ⟨z,hz,hw⟩ := k ε ha ((le_min_iff.mp hε).1) Y hy
  exact ⟨z,hz,l ε ha.le ((le_min_iff.mp hε).2) _ hw⟩

/-- A single index type works at every level of the iteration. -/
def Rows (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) : Prop :=
  ∃ (R C d : ℝ) (F : List (Perm E)),
    1 ≤ R ∧ 1 ≤ C ∧ 0 < d ∧ (∀ x ∈ F, Actor R x) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ Y : Perm E, Small r 1 ε Y →
      ∃ (y : ℕ → Perm E) (b : ℕ → Fin F.length → Perm E),
        y 0 = Y ∧ (∀ j, Small r 1 (ε * (1/2)^j) (y j)) ∧
        (∀ j i, Small r R (C * ε * (1/2)^j) (b j i)) ∧
        ∀ j, y j = Word.word (List.finRange F.length) F.get (b j) * y (j+1)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem FixedHalf.rows (h : FixedHalf E r) : Rows E r := by
  obtain ⟨R,C,d,F,hr,hc,hd,hF,k⟩ := h
  refine ⟨R,C,d,F,hr,hc,hd,hF,?_⟩
  intro ε hε hs Y hY
  let state (j : ℕ) := {f : Perm E // Small r 1 (ε * (1/2)^j) f}
  have progress (j : ℕ) (x : state j) :
      ∃ z : state (j+1), FixedAt E r R C F (ε * (1/2)^j) (x.val * z.val⁻¹) := by
    obtain ⟨z,hz,hw⟩ := k _ (half_pos hε j) ((half_le hε.le j).trans hs) x.val x.property
    have e : ε * (1/2:ℝ)^(j+1) = ε * (1/2)^j / 2 := by rw [pow_succ]; ring
    exact ⟨⟨z,e.symm ▸ hz⟩,hw⟩
  let start : state 0 := ⟨Y,by simpa using hY⟩
  let z : ∀ j, state j := Nat.rec (motive:=state) start (fun j x => (progress j x).choose)
  have iter (j : ℕ) : FixedAt E r R C F (ε * (1/2)^j) ((z j).val * (z (j+1)).val⁻¹) :=
    (progress j (z j)).choose_spec
  choose b hb hw using fun j => Word.Fixed.toWord (iter j)
  refine ⟨fun j => (z j).val,b,rfl,fun j => (z j).property,?_,?_⟩
  · intro j i
    rw [mul_assoc]
    exact hb j i
  · intro j
    rw [hw j,inv_mul_cancel_right]

end Critical
