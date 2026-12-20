import FourierTowerDiameter
/-!
# Two distinct exponent margins in one adaptive iteration

Order-one displacement of an individual comparison is at most
exp(-T/2). Pairwise normalized variation is at most exp(-(N-1)T)
and meets the next input's much stronger order-one threshold.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples HaefligerThurston.Refinement.Tuples
open Center Center.StageData Start
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}
  {i k l K N d m : ℕ} {θ α : ℝ} {V : Set (Space ι)}
  {G I : Type} [Monoid G] {h : I → ℕ} {B : Labels h d}

def limit (ι : Type) [Fintype ι] [DecidableEq ι] (N d k : ℕ) :=
  horizon ι N d k 1 + 2*Start.power ι N *
    (Variation.power ι N (afterD ι N d (k+1)) + Variation.power ι N (k+1+homCost ι N d))

def coarse (X : Bootstrap.Tower p) (i : ℕ) := Real.exp (-X.T i/2)
def fine (X : Bootstrap.Tower p) (i : ℕ) (α : ℝ) := Real.exp (-α*X.T (i+1))

lemma coarse_half (X : Bootstrap.Tower p) (i : ℕ) : coarse X i ≤ 1/2 := by
  rw [coarse,neg_div,Real.exp_neg,one_div]
  apply inv_anti₀ (by norm_num)
  linarith [X.time_large i,Real.add_one_le_exp (X.T i/2)]

lemma coarse_bound (X : Bootstrap.Tower p) (i : ℕ) {q : ℕ} (hq : θ*q ≤ 1/2) :
    scale X i * allowance X i θ ^ q ≤ coarse X i := by
  rw [scale,allowance,coarse,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hq (X.time_pos i).le]

lemma fine_bound (X : Bootstrap.Tower p) (i : ℕ) {q : ℕ} (hq : θ*q ≤ 1/2)
    (hn : α*p.κ + 1 ≤ ((N+2:ℕ):ℝ)) :
    scale X i ^ (N+2) * allowance X i θ ^ q ≤ fine X i α := by
  rw [scale,allowance,fine,X.geometric,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,
    Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hq (X.time_pos i).le,
    mul_le_mul_of_nonneg_right hn (X.time_pos i).le,X.time_pos i]

lemma comparison_to_motion (X : Bootstrap.Tower p) (i : ℕ) :
    coarse X i ≤ Real.exp (-X.T i/3) :=
  Real.exp_le_exp.mpr (by linarith [X.time_pos i])

def Result (X : Bootstrap.Tower p) (i : ℕ) (α : ℝ) {H : Radius}
    (s : Schedule ι H N) (π : Projection ι G) (R : Set G) (B : Labels h d)
    (k l : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (j : I) (w : List G), B.ok k j ∧ w.length ≤ 2^k+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, s.Word π R k g ∧ s.High π R k g ∧ s.Accuracy π k 1 g ∧
      torusGauge (π.selected g) 1 ≤ coarse X i) ∧
    (∀ g ∈ w, ∀ y ∈ w, s.Coherent π (k+1) g y ∧
      torusGauge (π.selected g * (π.selected y)⁻¹) 1 ≤ fine X i α) ∧
    z = Finsupp.single j (simplex w)

omit [Nonempty ι] in
lemma Result.spatial {H : Radius} {s : Schedule ι H N} {π : Projection ι G}
    {R : Set G} {z : I →₀ Normal G} (a : Result X i α s π R B k l z) :
    s.Spatial π R B k l 1 z := by
  obtain ⟨hz,j,w,hj,hw,hp,hg,hy,rfl⟩ := a
  exact ⟨hz,j,w,hj,hw,hp,fun g e => ⟨(hg g e).1,(hg g e).2.1,(hg g e).2.2.1⟩,
    fun g e y f => (hy g e y f).1,rfl⟩

theorem convert (ok : X.Ready i) (e : p.ε≤θ) (V : Set (Space ι))
    (hn : α*p.κ + 1 ≤ ((N+2:ℕ):ℝ))
    (hs : θ * ((Start.power ι N * Variation.power ι N k : ℕ):ℝ) ≤ 1/2)
    {π : Projection ι G} {R : Set G} {z : I →₀ Normal G}
    (a : (prepare (schedule N ok e V)).Spatial π R B k l 1 z) :
    Result X i α (prepare (schedule N ok e V)) π R B k l z := by
  let s := prepare (schedule N ok e V)
  have hc : s.t*s.R^Variation.power ι N k ≤ coarse X i := by
    have h := coarse_bound X i hs
    rw [pow_mul] at h;exact h
  have hf : s.t^(N+2)*s.R^Variation.power ι N k ≤ fine X i α := by
    have h := fine_bound X i hs hn
    rw [pow_mul (allowance X i θ)] at h;exact h
  have hh := hc.trans (coarse_half _ _)
  obtain ⟨hz,j,w,hj,hw,hp,hg,hy,rfl⟩ := a
  refine ⟨hz,j,w,hj,hw,hp,?_,?_,rfl⟩
  · intro g h
    have u := hg g h
    exact ⟨u.1,u.2.1,u.2.2,(Variation.small (hh.trans (by norm_num)) (hy g h g h).left u.2.2).trans hc⟩
  · intro g h y h'
    have u := hy g h y h'
    exact ⟨u,(Variation.diameter hh u (hg g h).2.2 (hg y h').2.2).trans hf⟩

end HaefligerThurston.Fourier.Tower
