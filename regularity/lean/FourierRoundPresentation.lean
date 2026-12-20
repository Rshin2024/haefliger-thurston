import FourierRoundCorrection
/-!
# Exactly the preliminary data needed to reenter the paired argument
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Real Wall.Tuples.Paired Center
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {t : Bootstrap.Parameters}
  {seed : Bootstrap.Seed t (Frame ι)} {st : Bootstrap.Stage (Frame ι)}

namespace Plan
variable {Q : Plan ι t}

structure Presentation (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) (m : ℕ)
    (st : Bootstrap.Stage (Frame ι)) where
  letters : Set (Lifts ι)
  graph : Net (Actual ι)
  pairs : Col st.payload.index (Actual ι)
  boundary : Col st.payload.index (Actual ι)
  a : ℕ
  b : ℕ
  bounds : Mix.Base (seed.view st) m letters (Mix.threshold Q.z Q.D) Q.raw
  tested : Presented (alphabet st.payload letters) graph
    (Tower.scale (seed.view st) m^2) (Tower.scale (seed.view st) m^Q.precision)
  vertices : (graph.points.card:ℝ) ≤ Q.size*(2+st.payload.width:ℝ)^Q.graph
  coupled : Terms (graph.couple (↑st.payload.kept) st.payload.h Q.d) a pairs
  exact : classes pairs - classes st.payload.chain = classes (st.payload.X.d boundary)
  correction : Packet (seed.view st) m (↑st.payload.kept) st.payload.h Q.d (Q.d+1) false b boundary
  count : ((a+b:ℕ):ℝ) ≤ Q.coef*(1+st.payload.width:ℝ)^Q.count

lemma Presentation.closed (v : Q.Presentation seed m st) (u : Q.live seed m st) :
    classes (st.payload.X.d v.pairs)=0 := by
  have a : classes v.pairs = classes (st.payload.X.d v.boundary + st.payload.chain) := by
    rw [map_add];exact sub_eq_iff_eq_add.mp v.exact
  rw [class_map (matrix_right st.payload.X) a,map_add,Matrix.square,zero_add,u.closed]

lemma pair_margin (Q : Plan ι t) (N : ℕ) : 2 ≤ Q.size*(2+N:ℝ)^Q.graph :=
  Q.two_power.trans (le_mul_of_one_le_right (by linarith [Q.two_power])
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N])))

lemma constrained (u : Q.live seed m st) :
    ((st.payload.kept.card*(st.payload.localWidth*(Q.p+1)^2):ℕ):ℝ) ≤
      Q.size*(2+st.payload.width:ℝ)^Q.graph := by
  let G := st.payload.width
  have h := Nat.mul_le_mul u.count (Nat.mul_le_mul_right ((Q.p+1)^2) u.taller)
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have hz : (G:ℝ)^2 ≤ (2+G:ℝ)^Q.graph :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by norm_num)) 2).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) G]) Q.two)
  exact le_trans (le_of_eq (by unfold G;ring))
    (mul_le_mul Q.vertices hz (sq_nonneg _) (by linarith [Q.two_power]))

lemma live.accepted (u : Q.live seed m st) (start : Q.Start seed)
    (hz : m=0 → st=seed.start) (ok : (seed.view st).Ready m)
    (v : Q.Presentation seed m st) (y : Q.allowed ok v.letters) :
    let B := rowPairs st.payload.X st.payload.kept
    Net.Contains st.payload.X (↑st.payload.kept) B ∧
      ∀ i≤Q.d, Initial.Accepted y.guard.scale (Initial.descend v.graph B i) := by
  let T := seed.view st
  have he : seed.T₀ ≤ T.T m :=
    (time_start seed).symm.le.trans (time_mono seed (Nat.zero_le m))
  have h₀ : exp (-Q.α*time seed m) ≤ Tower.scale T m ^2 := by
    rw [Tower.scale,←exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    change -Q.α*T.T m ≤ _
    linarith [mul_le_mul_of_nonneg_right Q.order (T.time_pos m).le]
  have hw : log (2+(st.payload.width:ℝ)) ≤ Q.W₀*T.T m := by
    rw [mul_comm];exact (div_le_iff₀ Q.globalPos).mp ((u.fits hz).global_le.trans ok.width)
  exact admission ok Q.budget.radius y.guard u.data v.tested
    (fun _ a => Or.inl (Or.inl a)) h₀ Q.initial (one_mul _).symm.le
    (start.coarse.trans (exp_le_exp.mpr he)) le_rfl (Q.pair_margin _)
    v.vertices (constrained u) (start.fine.trans (exp_le_exp.mpr he)) hw Q.tight

end Plan

end HaefligerThurston.Fourier.Tower.Round
