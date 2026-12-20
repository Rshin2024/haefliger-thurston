import FourierRoundFinish
/-!
# A measured finite row state and its normalized cycle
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

open Real Wall.Tuples.Paired

structure Frame (ι : Type) [Fintype ι] where
  index : Type
  h : index→ℕ
  X : Matrix (shape (Actual ι)) h
  mark : Mark X
  kept : Finset index
  axes : index→Finset (ι→ℤ)
  age : ℕ
  grades : Age.Grades h age
  history : ℕ→Set (Lifts ι)
  chain : Col index (Actual ι)
  localWidth : ℕ
  width : ℕ

namespace Frame
variable (f : Frame ι)

def actors := Round.actors f.X (↑f.kept)

def small := Round.relative f.X (↑f.kept) ∪ (Age.entries f.chain ∪ Age.ratios f.chain)

def initial (M : ℕ→ℝ) (s : ℕ) :=
  ∀ g∈f.actors ∪ f.small, ∀ r, s≤r → torusGauge g r ≤ M r

def footprint (W W₀ : ℝ) :=
  max (log (2+(f.localWidth:ℝ))/W) (log (2+(f.width:ℝ))/W₀)

end Frame

structure Current {t : Bootstrap.Parameters}
    (seed : Bootstrap.Seed t (Frame ι)) (m : ℕ) (st : Bootstrap.Stage (Frame ι))
    (C p d : ℕ) (W W₀ α : ℝ) : Prop where
  age : st.payload.age = m
  root : st.payload.mark.at0 ∈ st.payload.kept
  rank : ∀ j, (st.payload.axes j).card ≤ st.payload.h j
  symmetry : Scope.Symmetric st.payload.X st.payload.axes
  past : Age.Prior seed st.payload.age st.payload.history
  data : Data st.payload.X (↑st.payload.kept) st.payload.history st.payload.grades C p
    st.payload.localWidth (exp (-α*time seed m))
  count : st.payload.kept.card ≤ st.payload.width
  taller : st.payload.localWidth ≤ st.payload.width
  width : st.payload.footprint W W₀ ≤ st.w
  terms : Terms (Plain (↑st.payload.kept) st.payload.h d d) st.payload.width st.payload.chain
  closed : classes (st.payload.X.d st.payload.chain)=0
  small : ∀ g∈st.payload.small, torusGauge g 1 ≤ exp (-α*time seed m)
  high : st.payload.initial st.M t.r₀
  projects : ∀ i∈(pack st.payload.chain).support, ∀ a∈i.2.val, (torus ι).ρ (Mix.pick a)=a

variable {t : Bootstrap.Parameters} {seed : Bootstrap.Seed t (Frame ι)}
    {st : Bootstrap.Stage (Frame ι)} {W W₀ α : ℝ} {d : ℕ} {z : Mix.Profile}

lemma threshold (z : Mix.Profile) (D : ℕ) : Mix.threshold z D ≤ 1/4 := by
  have h : chart (2*z.len D) ≤ 1/2 := by
    rw [chart,div_le_iff₀ (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2),
      Nat.cast_nonneg (α:=ℝ) (2*z.len D)]
  exact (min_le_right _ _).trans (by linarith)

lemma Current.chart (u : Current seed m st C p d W W₀ α)
    (hb : Budget (C*p) (Mix.threshold z D) seed.T₀) :
    ∀ g∈st.payload.actors, torusGauge g 1 ≤ Mix.threshold z D := by
  rintro _ ⟨i,hi,q,hq,a,ha,rfl⟩
  have c := full_mem (u.data.paid i hi) hq a ha
  exact (c.actor (fun _ => (st.payload.grades.le i _).trans (u.data.low _ hi).le)
    u.past (Mix.threshold_pos _ _) (threshold _ _) hb).2.2

lemma Current.fits (u : Current seed m st C p d W W₀ α) (hz : m=0 → st=seed.start) :
    Fits (seed.view st) m st.payload.localWidth st.payload.width W W₀ := by
  refine ⟨?_,?_,u.taller⟩
  · rw [Mix.view_w hz];exact (le_max_left _ _).trans u.width
  · rw [Mix.view_w hz];exact (le_max_right _ _).trans u.width

lemma Current.raw (u : Current seed m st C p d W W₀ α) (hz : m=0 → st=seed.start)
    (hb : Budget (C*p) (Mix.threshold z D) seed.T₀) {c : ℕ→ℝ} (hc : ∀ r, 1≤c r) :
    Mix.Base (seed.view st) m st.payload.actors (Mix.threshold z D) c := by
  refine ⟨u.chart hb,fun f hf r h => ?_⟩
  have he := one_le_exp_iff.mpr (mul_nonneg t.Cnn ((seed.view st).time_pos m).le)
  apply (u.high f (Or.inl hf) r h).trans
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans (base_one (seed.view st) m r)) (hc r))
  rw [rawBase,view_M hz]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (st.nn r)) he)

end HaefligerThurston.Fourier.Tower.Round
