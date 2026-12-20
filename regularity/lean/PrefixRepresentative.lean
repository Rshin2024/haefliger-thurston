import PrefixEncoding
/-!
# A single nominal representative for actual torus lifts

The definition uses only the nominal cube, the clock and the precision.
The effective radius, any prior witness and the allowance are absent.
All bounds are explicit polynomials for fixed dimension and precision.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t H h R S M : ℝ}
    {N : ℕ} {X : Jet ι} {g j : Field ι} {v : Space ι}

def representative (t H : ℝ) (N : ℕ) (g : Field ι) :=
  encode t H N (solve (nominal H N) g N)

lemma rep_total (ht : 0<t) (hH : 0≤H) (hN : 2≤N) (g : Field ι) :
    total t N (representative t H N g) = solve (nominal H N) g N :=
  encode_total ht hH hN (solve_cube (by unfold nominal;positivity) _ _)

lemma rep_id (t : ℝ) (hH : 0≤H) (N : ℕ) :
    representative t H N (id:Field ι) = 0 := by
  rw [representative,solve_id (by unfold nominal;positivity),encode_zero t hH]

lemma rep_shift (t : ℝ) (hH : 0≤H) (N : ℕ) (hg : Chart g) (hw : Commutes v g)
    (a : ℕ) : Invariant v (representative t H N g a) := by
  have hl : 0 ≤ nominal H N := by unfold nominal;positivity
  exact encode_shift t hH N (solve_cube hl g N).toRegular (solve_shift hl hg hw N) a

lemma rep_close (u : Regime ι (nominal H N) M t) (hH : 0≤H) (hs : 0≤S)
    (hg : Chart g) (hj : Chart j) (ha : Near (t*M) g id) (hb : Near (t*M) j id)
    (he : Near (t^N*S) g j) (a : ℕ) (h : a ∈ Ico 1 N) (i : ι) (k : ι → ℤ) :
    ‖modes (representative t H N g a) i k - modes (representative t H N j a) i k‖ ≤
      t^(N-a)*(2*loss ι (nominal H N)*S) := by
  have hl := zero_le_one.trans u.hl
  apply encode_close u.ht hH (mul_nonneg (mul_nonneg (by norm_num) u.loss_nn) hs) h
    (solve_cube hl g N).smooth.continuous (solve_cube hl j N).smooth.continuous
  exact (u.solve_near hg hj ha hb he N).mono (le_of_eq (by ring))

def work (ι : Type) [Fintype ι] (H R : ℝ) (N : ℕ) :=
  loss ι (nominal H N)*N*R+R

def threshold (ι : Type) [Fintype ι] (H R : ℝ) (N : ℕ) :=
  speed ι (nominal H N) (work ι H R N)

def errorCost (ι : Type) [Fintype ι] (H R : ℝ) (N : ℕ) :=
  price ι (nominal H N) (work ι H R N) R N

def allowance (ι : Type) [Fintype ι] (H R : ℝ) (N : ℕ) :=
  2*errorCost ι H R N + (N+1:ℝ)*R

structure Setup (ι : Type) [Fintype ι] (t H R : ℝ) (N : ℕ) : Prop where
  ht : 0<t
  hu : t≤1
  hr : 0≤R
  hH : 1≤H
  hN : 2≤N
  clock : t * threshold ι H R N ≤ 1

namespace Setup
variable (u : Setup ι t H R N)
include u

omit [DecidableEq ι] in
lemma regime : Regime ι (nominal H N) (work ι H R N) t := by
  have a := zero_le_one.trans (basic ι (zero_le_one.trans (nom_one u.hH u.hN))).1
  have b := u.hr
  exact ⟨nom_one u.hH u.hN,by unfold work;positivity,u.ht,u.hu,u.clock⟩

omit [DecidableEq ι] in
lemma error_nn : 0≤errorCost ι H R N := u.regime.price_nn u.hr _

lemma input (e : Effective t H h R N X) :
    Small (t*work ι H R N) (total t N X) :=
  (e.field u.ht u.hu u.hr u.hH u.hN).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u.hr) u.ht.le)

lemma near_id (e : Represents t H h R N X g) : Near (t*work ι H R N) g id := by
  have hm := (total_regular t e.regular).moves
    (e.toEffective.field u.ht u.hu u.hr u.hH u.hN)
  apply (e.close.trans hm).mono
  have hh : t^N*R ≤ t*R :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one u.ht.le u.hu (by have := u.hN;omega)) u.hr
  unfold work
  linarith

theorem field_error (hg : Chart g) (e : Represents t H h R N X g) :
    Near (t^N*errorCost ι H R N) (total t N (representative t H N g)) (total t N X) := by
  rw [rep_total u.ht (zero_le_one.trans u.hH) u.hN]
  exact u.regime.field_error hg (u.near_id e) (e.toEffective.cube (zero_le_one.trans u.hH))
    (u.input e.toEffective) e.close

theorem represents (hh : 0 ≤ h) (hg : Chart g) (e : Represents t H h R N X g) :
    Represents t H (min H (N*h)) (allowance ι H R N) N (representative t H N g) g := by
  have hH := zero_le_one.trans u.hH
  have hl := zero_le_one.trans u.regime.hl
  have he := u.field_error hg e
  rw [rep_total u.ht hH u.hN] at he
  have hs := (solve_cube hl g N).smooth.continuous
  have hy := encode_effective u.ht u.hu hH hh u.hr u.error_nn hs e.toEffective he
  have hr := u.hr
  have h₀ := u.error_nn
  refine ⟨hy.enlarge u.ht.le (by unfold allowance;linarith),?_⟩
  rw [rep_total u.ht hH u.hN]
  apply (u.regime.map_error hg (u.near_id e) (e.toEffective.cube hH)
    (u.input e.toEffective) e.close).mono
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg u.ht.le _)
  change R+2*errorCost ι H R N ≤ _
  unfold allowance
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hr]

end Setup
end HaefligerThurston.Prefix.Torus
