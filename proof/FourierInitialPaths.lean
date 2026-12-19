import FourierInitialStrong
/-!
# Global-width paths are charged only against preliminary precision
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Initial
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Mix

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m L r : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b c d : Actual ι} {f : Bool} {z : Profile} {P : Wall.Price}
  {h : I → ℕ} {x : I →₀ Normal (Actual ι)} {δ ε : ℝ}

open Real
variable {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {W C θ : ℝ} {N : ℕ}

lemma enough (W : ℝ) (q n : ℕ) :
    ∃ N : ℕ, 1+(q:ℝ)*W+((n+2:ℕ):ℝ) ≤ N := exists_nat_ge _

lemma preliminary (X : Bootstrap.Tower t) (i : ℕ) {q : ℕ}
    (hc : C ≤ exp (X.T i)) (hl : log (2+(L:ℝ)) ≤ W*X.T i)
    (hn : 1+(q:ℝ)*W+((n+2:ℕ):ℝ) ≤ N)
    (hd : δ ≤ Tower.scale X i^N)
    (hm : (m:ℝ) ≤ C*(2+L:ℝ)^q) :
    m*δ ≤ Tower.scale X i^(n+2) := by
  have hw := (log_le_iff_le_exp (by positivity : (0:ℝ)<2+L)).mp hl
  have e := hm.trans (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hw q)
    (by positivity) (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right e (pow_nonneg (scale_pos _ _).le _)).trans
  rw [Tower.scale,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hn (X.time_pos i).le]

lemma along (ok : X.Ready i) (e : t.ε≤θ)
    (u : Guard (schedule n ok e ∅) U z P D) {q : ℕ}
    (hc : C ≤ exp (X.T i)) (hl : log (2+(L:ℝ)) ≤ W*X.T i)
    (hn : 1+(q:ℝ)*W+((n+2:ℕ):ℝ) ≤ N)
    (hd : δ ≤ Tower.scale X i^N)
    (hm : (m:ℝ) ≤ C*(2+L:ℝ)^q)
    (hk : k≤z.level 0) (hK : K≤z.len 0)
    (a₀ : Entry (schedule n ok e ∅) U k K a)
    (walk : Walk (Strong (schedule n ok e ∅) U k K δ) a b m) :
    u.scale.near 0 true a b :=
  enter u (Strong.walk a₀ walk) hk hK (preliminary X i hc hl hn hd hm)

omit [DecidableEq ι] in
lemma ratio_near {g h : Lifts ι} (x : torusGauge (g*h⁻¹) 1 ≤ δ) :
    Near δ (action g) (action h) := by
  intro y
  have e := ((Tame.size _ _ (action h y)).value).trans x
  rwa [AffinePlot.Sheets.displacement,Pi.sub_apply,action_mul,Function.comp_apply,
    action_inv,id_eq] at e

lemma match_pair {g h : Lifts ι} (w : Safe s U k K)
    (hg : Word s U k K g) (hh : Word s U k K h)
    (x : torusGauge (g*h⁻¹) 1 ≤ δ) :
    Strong s U k K δ ((torus ι).ρ g) ((torus ι).ρ h) := by
  obtain ⟨a,b⟩ := Entry.of_word hg w rfl
  obtain ⟨c,d⟩ := Entry.of_word hh w rfl
  exact ⟨a,c,by rw [b,d];exact ratio_near x⟩

end HaefligerThurston.Fourier.Tower.Initial
