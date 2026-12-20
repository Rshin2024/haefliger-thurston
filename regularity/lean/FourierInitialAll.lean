import FourierInitialCard
import FourierMixPath
/-!
# Uniform preliminary admission for every net through the chosen degree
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

open Wall.Tuples.Paired Real Filter
variable {N : Net (Actual ι)} {B : Finset (Actual ι × Actual ι)}
  {R C W θ : ℝ} {q A : ℕ} {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

lemma descend_eq {G : Type} [Group G] (N : Net G) (B : Finset (G × G)) (i : ℕ) :
    descend N B i = (fun N : Net G => N.next B)^[i] N := by
  induction i with
  | zero => rfl
  | succ i ih => rw [descend,Function.iterate_succ_apply',ih]

def Accepted (R : Scale (Actual ι)) (N : Net (Actual ι)) :=
  ∀ a∈N.points, R.near 0 false a 1 ∧ R.near 0 true a (N.choose a)

theorem all (ok : X.Ready m) (e : t.ε≤θ)
    (u : Guard (schedule n ok e ∅) U z P D)
    (h : Ready (schedule n ok e ∅) U k K ε δ N B)
    (hk : k≤z.level 0) (hK : 4^p*K≤z.len 0)
    (hε : ε≤R*Tower.scale X m^2) (hr : 9^p*R≤exp (X.T m))
    (hδ : δ≤Tower.scale X m^A)
    (hC : 2≤C*(2+L:ℝ)^q)
    (a : (N.points.card:ℝ) ≤ C*(2+L:ℝ)^q) (b : (B.card:ℝ) ≤ C*(2+L:ℝ)^q)
    (hc : gain C p ≤ exp (X.T m)) (hl : log (2+(L:ℝ)) ≤ W*X.T m)
    (hn : 1+(width q p:ℝ)*W+((n+2:ℕ):ℝ) ≤ A) :
    ∀ i≤p, Accepted u.scale (descend N B i) := by
  intro i hi x hx
  have h₀ := (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 0<4) hi)).trans hK
  have w := (u.at_level (Nat.zero_le _)).mono hk h₀
  have d := h.iterated u.signed w
  have v := d.point x hx
  obtain ⟨l,hd,q⟩ := d.distance x hx
  refine ⟨(u.active (Nat.zero_le _)).mpr
    ⟨v.left.mono hk h₀,v.right.mono hk h₀,v.close.mono ?_⟩,enter u q hk h₀ ?_⟩
  · have hv := coarse_bound hε hr hi
    have hz := (schedule n ok e (∅ : Set (Space ι))).big (z.level 0)
    exact hv.trans (le_mul_of_one_le_right (scale_pos _ _).le (one_le_two.trans hz))
  · have he := preliminary X m hc hl hn hδ (price_path hC a b hi hd)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] at he
    exact he

lemma uniform_constants (C R : ℝ) (p : ℕ) :
    ∀ᶠ T in Filter.atTop, 9^p*R≤exp T ∧ gain C p≤exp T :=
  (Real.tendsto_exp_atTop.eventually_ge_atTop _).and
    (Real.tendsto_exp_atTop.eventually_ge_atTop _)

end HaefligerThurston.Fourier.Tower.Initial
