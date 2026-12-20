import PathsRouteAction

/-!
# The finite budget for all marked path operations

For each unit decrease of total degree we reserve p+3 steps.
One is for the initial parameter restriction, at most p for a
word of original actors, one for regrouping in the sheet kernels
and one for the positional splitting.
-/

noncomputable section
namespace HaefligerThurston.Paths

def reserve (p : ℕ) := 1+(p+2)*(p+3)

namespace Manual
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Localize Sheets
open scoped Diagram Classical

variable {ι I : Type} [Fintype ι] {p t k r n m j : ℕ}
  {B : Manual ι I p} {D : Localize.Gate ι p t} {i l : I}
  {a : Gauge.Tag ι} {z : Bundle ι}

def level (p k r : ℕ) := k+1+(p+2-r)*(p+3)
def stageBefore (p k r : ℕ) := level p k r - 1
def prepareAt (p k r : ℕ) := level p k r - 2

lemma level_start (p k : ℕ) : level p k (p+2) = k+1 := by simp [level]
lemma level_bound (h : k+Paths.reserve p≤t) (r : ℕ) : level p k r ≤ t := by
  unfold level Paths.reserve at *
  rw [add_assoc]
  exact (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sub_le (p+2) r)) _) _).trans h

lemma budget_step (w : r≤p+1) (k : ℕ) :
    level p k r = level p k (r+1) + (p+3) := by
  unfold level
  rw [show p+2-r=(p+2-(r+1))+1 by omega,Nat.succ_mul];simp only [Nat.add_assoc]

lemma preparation (w : r≤p+1) (k : ℕ) :
    level p k (r+1)+1+p ≤ prepareAt p k r := by
  rw [prepareAt,budget_step w];omega

lemma after_prepare (w : r≤p+1) (k : ℕ) :
    prepareAt p k r + 1 = stageBefore p k r := by
  rw [prepareAt,stageBefore,budget_step w];omega

lemma after_split (p k r : ℕ) : stageBefore p k r+1 = level p k r := by
  unfold stageBefore level;omega

lemma before_limit (h : k+Paths.reserve p≤t) (r : ℕ) : stageBefore p k r<t := by
  have a := after_split p k r
  have b := level_bound h r
  omega

lemma before_prepare (h : k+Paths.reserve p≤t) (w : r≤p+1) : prepareAt p k r<t := by
  have a := after_prepare w k
  have b := before_limit h r
  omega

lemma charge_ok (h : k+Paths.reserve p≤t) (w : r≤p+1) : level p k (r+1) < t :=
  (Nat.le_add_right _ p |>.trans (preparation w k)).trans (before_prepare h w).le

def saved (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ) (i : I) (n : ℕ) :=
  Color.Saved (κ:=Set ι) D k (B.stage i) (B.label i).walls n

def token (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ) (i : I) (n : ℕ) :=
  Joint.group D k (B.stage i) (B.label i).walls (B.list i) n

lemma fee_le {a b : ℕ} (v : a ≤ p+3+2^(p+2)) (u : b ≤ p+2) :
    Joint.size ι * a * 2^b ≤ price ι p :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ v) (Nat.pow_le_pow_right (by decide) u)

lemma split_le (h : n≤p+1) : Joint.size ι*2^n ≤ price ι p := by
  have w := fee_le (ι:=ι) (show 1≤p+3+2^(p+2) from
    (show 1≤p+3 by omega).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_succ _))
  rwa [mul_one] at w

variable [Nonempty ι]

lemma regroup (v : k+Paths.reserve p≤t) (u : r≤p+1) (h : n≤p+1)
    (m : Terms (B.saved D (prepareAt p k r) i n) j z) (s : memberOf (B.list i) z) :
    Terms (B.token D (stageBefore p k r) i n) (j*2^n) z := by
  rw [← after_prepare u k]
  exact Joint.extract m (before_prepare v u) (h.trans (Nat.le_succ _)) s

lemma lower (v : k+Paths.reserve p≤t) (u : r≤p+1) (h : n+1≤p+1)
    (e : B.token D (level p k (r+1)) i (n+1) z) :
    Terms (B.token D (stageBefore p k r) i n) (price ι p) ((W ι).d z) := by
  have b : n+2≤p+3+2^(p+2) := (show n+2≤p+3 by omega).trans (Nat.le_add_right _ _)
  refine Terms.enlarge (regroup v u (by omega) ?_ (member_d e.1)) (fee_le b (by omega))
  apply e.2.map
  intro y f
  have g := Color.Saved.down f (charge_ok v u) (by omega)
  have a := preparation u k
  exact g.relax fun _ t => Color.Saved.less t Set.Subset.rfl (by omega) (by omega)

variable [DecidableEq ι]

lemma action (v : k+Paths.reserve p≤t) (u : r≤p+1) (h : m+n≤p+1)
    (w : B.Word D i l m a) (e : B.token D (level p k (r+1)) i n z) :
    Terms (B.token D (stageBefore p k r) l (m+n)) (price ι p) ((W ι).act a z) := by
  have b : 2^(m+n)≤p+3+2^(p+2) := (Nat.pow_le_pow_right (by decide : 0<2)
    (h.trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  have t' : memberOf (B.list l) ((W ι).act a z) := by
    obtain ⟨_,f,_⟩ := w
    exact Sheets.weak (member_act e.1 _) f.hide
  refine Terms.enlarge (regroup v u h ?_ t') (fee_le b (by omega))
  apply e.2.map
  exact fun _ b => w.act b (preparation u k) (before_prepare v u).le (by omega)

end Manual
end HaefligerThurston.Paths
