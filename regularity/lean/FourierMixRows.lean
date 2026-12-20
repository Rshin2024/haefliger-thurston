import FourierMixPlan
/-!
# Actual differential rows at the local Bridge price

The switched calculation is on the very same matrix and ignores only
the size and frequency tests beyond the prescribed finite depth.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Center Center.StageData

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {z : Profile} {P : Wall.Price} {h : I → ℕ}
  {x : I →₀ Normal (Actual ι)} {B : Labels h (p+1)}

def Y (s : Schedule ι H n) (p : ℕ) := (formalResolution ι H n).labels s (p+1)
def assigned (s : Schedule ι H n) (z : Profile) (D p : ℕ) := tags z D (Y s p)
def matrix (s : Schedule ι H n) := (formalResolution ι H n).actual (torus ι) s.t
def contraction (s : Schedule ι H n) := (formalResolution ι H n).actualCon (torus ι) s.t

lemma row_terms (s : Schedule ι H n) (R : Set (Actual ι)) {j : (formalResolution ι H n).index}
    (e : (Y s p).ok k j) :
    Terms (Cluster.items (poly ⌈H.val⌉₊) (s.actualWords (torus ι) R) (Y s p)
      (k+row ι n p) ((formalResolution ι H n).height j-1))
      (Wall.Tuples.allowance ⌈H.val⌉₊ (k+row ι n p)) ((matrix s).row j) := by
  let A := formalResolution ι H n
  have v := transfer_bound (ω:=(torus ι).evaluate s.t) (σ:=(torus ι).sectionAt H n s.t)
    (s.flow_word_graph (torus ι) R) (s.log_word_graph (torus ι) R)
    (A.row_bound s (p+1) (Nat.le_ceil _)) (A.fill_bound s (p+1) (Nat.le_ceil _))
  exact Cluster.slice_terms (v.1 k j e) ((matrix s).homogeneous j)

namespace Permit
variable (u : Permit s U z P D p)

lemma take (hi : i+1≤D) (v : z.level i ≤ k) (w : k ≤ result ι n p (z.level i) (z.len i))
    (g : Terms (Cluster.items (poly ⌈H.val⌉₊)
      (s.actualWords (torus ι) (raw s U (z.level i) (z.len i))) B k l)
      (Wall.Tuples.allowance ⌈H.val⌉₊ k) x) :
    Terms (u.guard.scale.centered (tags z D B) h (i+1) l) (P.w i) x := by
  have h₀ := u.code.level i
  have h₁ := (Nat.mul_le_mul_right (z.len i) (Nat.pow_le_pow_right (by decide : 0<2) w)).trans
    (u.code.len i)
  have hc : k ≤ bill ι n p z D := by
    have := z.inc hi
    unfold bill
    omega
  exact (u.guard.send hi v (by omega) h₁ (u.live_at hi w) g).enlarge (u.budget hc i)

lemma inactive {R : Set (Actual ι)} {r : Schedule ι H n}
    {B' : Labels h (p+1)} (hi : D < i+1) (v : k ≤ bill ι n p z D)
    (g : Terms (Cluster.items (poly ⌈H.val⌉₊) (r.actualWords (torus ι) R) B' k l)
      (Wall.Tuples.allowance ⌈H.val⌉₊ k) x) :
    Terms (u.guard.scale.centered (tags z D B) h (i+1) l) (P.w i) x :=
  (u.guard.unrestricted hi (fun _ h => False.elim (hi.not_ge h)) g).enlarge (u.budget v i)

theorem rows (i : ℕ) (j : (formalResolution ι H n).index)
    (e : (formalResolution ι H n).height j ≤ p) (v : (assigned s z D p).ok i j) :
    Terms (u.guard.scale.centered (assigned s z D p) (formalResolution ι H n).height
      (i+1) ((formalResolution ι H n).height j-1)) (P.w i) ((matrix s).row j) := by
  by_cases hi : i+1 ≤ D
  · have a := start_le ι n p (z.level i) (z.len i)
    have y : (Y s p).ok _ j := (Y s p).weaken a (v (by omega))
    exact u.take hi (a.trans (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      (row_terms s _ y)
  · obtain ⟨r,ht,hs,ho⟩ := switch s ∅
    have y : (Y r p).ok p j := (labels_all r ho _ _ _).mpr
      ⟨e.trans (Nat.le_succ _),by rw [hs];exact Supports.empty _⟩
    have t := row_terms r Set.univ y
    rw [matrix,ht] at t
    exact u.inactive (B:=Y s p) (by omega) (by unfold bill;omega) t

end Permit
end HaefligerThurston.Fourier.Tower.Mix
