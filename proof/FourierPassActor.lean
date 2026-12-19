import FourierPassRecover
/-!
# Same-order estimates for a single old normalized multiplication
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h x y : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

def overhead (ι : Type) [Fintype ι] (r : ℕ) :=
  1 + Tame.fee (r-1) 3 3 * inversePrice ι r

lemma overhead_ge (ι : Type) [Fintype ι] (r : ℕ) : 1 ≤ overhead ι r :=
  le_add_of_nonneg_right (mul_nonneg (Tame.fee_nn (by norm_num) _ _)
    ((by norm_num : (0:ℝ)≤2).trans (inversePrice_ge _ _)))

def move (g h x : Lifts ι) := g*x*h⁻¹

lemma move_eq (g h x : Lifts ι) (v : Space ι) :
    action (move g h x) v = action g (action x (action h⁻¹ v)) := rfl

lemma move_pair (a : torusGauge g 1 ≤ 1/2)
    (u : Near δ (action x) (action y)) (h : Lifts ι) :
    Near (2*δ) (action (move g h x)) (action (move g h y)) :=
  fun v => (Mix.action_lip (Cut.first a) _ _).trans
    (mul_le_mul_of_nonneg_left (u (action h⁻¹ v)) (by norm_num))

lemma move_close (a : torusGauge g 1 ≤ 1/2)
    (u : Near δ (action g) (action h)) (e : Near δ (action x) id) :
    Near (3*δ) (action (move g h x)) id := by
  have w : Near δ (action (move g h 1)) id := by
    intro v
    have h₀ : action h (action h⁻¹ v) = v := by simpa using action_inv h⁻¹ v
    have q := u (action h⁻¹ v)
    rw [h₀] at q;exact q
  exact ((move_pair (y:=1) a e h).trans w).mono (le_of_eq (by ring))

variable [DecidableEq ι]

lemma move_size (ag : torusGauge g 1 ≤ 1/2) (ah : torusGauge h 1 ≤ 1/2)
    (ax : torusGauge x 1 ≤ 1) (e : 1≤r) (a : torusGauge g r ≤ B)
    (b : torusGauge h r ≤ B) (c : torusGauge x r ≤ B) :
    torusGauge (move g h x) r ≤ overhead ι r*B := by
  have hl := (Tame.gauge_nn _ _).trans b
  have hu : B ≤ inversePrice ι r*B := le_mul_of_one_le_left hl (one_le_two.trans (inversePrice_ge _ _))
  have z : 0 ≤ inversePrice ι r*B := hl.trans hu
  have h₁ := reverse_first ah
  have he : r-1+1=r := by omega
  have f : ∀ w ∈ [g,x,h⁻¹], torusGauge w 1 ≤ 3 ∧
      torusGauge w (r-1+1) ≤ inversePrice ι r*B := by
    intro w hw
    rw [he]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨by linarith,a.trans hu⟩
    · exact ⟨by linarith,c.trans hu⟩
    · exact ⟨by linarith,inverse_linear ah b⟩
  have k := Tame.word (m:=3) (by norm_num) z [g,x,h⁻¹] f le_rfl
  rw [he,List.prod_cons,List.prod_cons,List.prod_cons,List.prod_nil,mul_one,←mul_assoc] at k
  apply k.trans
  rw [overhead,add_mul,one_mul,mul_assoc]
  exact le_add_of_nonneg_left hl

structure Row (ι : Type) [Fintype ι] (t : ℝ) (A K r₀ : ℕ) (M : ℕ→ℝ)
    (a b : Actual ι) : Prop where
  left : (torus ι).ρ (Mix.pick a)=a
  right : (torus ι).ρ (Mix.pick b)=b
  chart : torusGauge (Mix.pick a) 1 ≤ 1/2 ∧ torusGauge (Mix.pick b) 1 ≤ 1/2
  close : Near (t^A) (action (Mix.pick a)) (action (Mix.pick b))
  old : ∀ r≤K, torusGauge (Mix.pick a) r ≤ t⁻¹ ∧ torusGauge (Mix.pick b) r ≤ t⁻¹
  high : ∀ r, r₀≤r → torusGauge (Mix.pick a) r ≤ M r ∧ torusGauge (Mix.pick b) r ≤ M r

omit [DecidableEq ι] in
lemma row_projects {a b c : Actual ι} {A K : ℕ} (e : Row ι t A K r₀ M a b)
    (h : (torus ι).ρ x=c) :
    (torus ι).ρ (move (Mix.pick a) (Mix.pick b) x) = a*c*b⁻¹ := by
  rw [move,map_mul,map_mul,map_inv,e.left,e.right,h]

end HaefligerThurston.Fourier.Tower.Pass
