import FourierCenterFocus
/-!
# Geometric input to the Wall central extension argument

Every strided stage uses the very same clock and final precision.
The control certificate supplies the graded section, projection,
rectangular hull, reference test, and embedded differential rows.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center.Plan
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N k : ℕ}
  (s : Schedule ι H N) (p : ℕ) (e : n+1≤N)
  (b : UpperBlock ι H n) (hb : b.Valid (stages ι H (n+1)))

lemma project {U : Set (High ι H n)} (a : (cluster s p e).good k U) :
    (cluster s p (Nat.le_of_succ_le e)).good (k+1) (lower ι H n '' U) := by
  apply (good_iff s p _ _ _).mpr
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact support_lower (support_set s p e _ a x hx)
  · intro u
    have he := level_mono ι N p (Nat.le_succ k)
    have g := on_set s p e _ a (s.live_mono he u)
    exact larger_set (grouped_base s.pos.le s.unit (s.nn _) g) s.pos.le
      (s.rad_mono he) (paid s p k (Nat.le_of_succ_le e)).base

lemma section_ok {U : Set (Low ι H n)} (a : (cluster s p (Nat.le_of_succ_le e)).good k U)
    {x : Low ι H n} (hx : x ∈ U) :
    (cluster s p e).good (k+1) ((coords b s.t).sectionPoint x '' U) := by
  apply (good_iff s p _ _ _).mpr
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    have w := support_set s p _ _ a
    rw [section_point]
    exact support_section _ (w _ hx) (w _ hy)
  · intro u
    have he := level_mono ι N p (Nat.le_succ k)
    have g := on_set s p _ _ a (s.live_mono he u)
    exact larger_set (grouped_section b s.pos (s.nn _) (zero_le_one.trans (s.range _).inner)
      (by omega) g hx) s.pos.le (s.rad_mono he) (paid s p k (Nat.le_of_succ_le e)).section_bound

lemma rectangle_ok {U : Set (High ι H n)} (a : (cluster s p e).good k U) :
    (cluster s p e).good (k+1) ((coords b s.t).rectangle U) := by
  apply (good_iff s p _ _ _).mpr
  refine ⟨support_hull b s.t (support_set s p e _ a),fun u => ?_⟩
  have he := level_mono ι N p (Nat.le_succ k)
  have g := on_set s p e _ a (s.live_mono he u)
  exact larger_set (grouped_hull b s.pos s.unit (s.nn _) (zero_le_one.trans (s.range _).inner)
    (by omega) g) s.pos.le (s.rad_mono he) (paid s p k (Nat.le_of_succ_le e)).center

include hb

theorem control :
    (coords b s.t).Control b.con (test s p e b hb) (cluster s p (Nat.le_of_succ_le e))
      p (height ι H (n+1) p) (width ι H (n+1) p) (Test.rowFactor (p+1)) where
  root := rooted s p e b hb
  rows := rows s p e b hb
  project _ _ a := ⟨_,project s p e a,Set.Subset.rfl⟩
  section_ok _ _ a _ hx := ⟨_,section_ok s p e b a hx,Set.Subset.rfl⟩
  hull _ _ a := ⟨_,rectangle_ok s p e b a,Set.Subset.rfl⟩
  focus k _ u _ ha := ⟨localTest s p b k,hb.bounded _ p,at_vertex s p e b hb u ha⟩

end HaefligerThurston.Fourier.Center.Plan
