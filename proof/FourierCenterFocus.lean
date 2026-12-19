import FourierCenterRows
/-!
# One central test for every reference in an admissible high cloud

The central bound starts at the price of a centered rectangle. The
balanced tensor contraction only doubles this allowance at each of
its internal levels. The resulting cloud is restored at the next
uniform outer level.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center.Plan
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N k : ℕ}
  (s : Schedule ι H N) (p : ℕ) (e : n+1≤N)
  (b : UpperBlock ι H n) (hb : b.Valid (stages ι H (n+1)))
  {U : Set (High ι H n)} {a : Low ι H n}

def startBound (n k : ℕ) := centerCost ι H n (s.bound (level ι N p k))

lemma start_ge (n k : ℕ) : s.bound (level ι N p k) ≤ startBound s p n k :=
  center_ge ι H n (s.nn _)

lemma start_nn (n k : ℕ) : 0 ≤ startBound s p n k := (s.nn _).trans (start_ge s p n k)

def localTest (k : ℕ) := b.test (choice s (n+1) (level ι N p k) (start_nn s p n k))

include hb

lemma center (u : (cluster s p e).good k U) (ha : a ∈ (coords b s.t).lower '' U) :
    ∃ W, (localTest s p b k).cloud.good 0 W ∧
      ∀ z ∈ (coords b s.t).axes U, z*(coords b s.t).anti a ∈ W := by
  by_cases h : s.Live (level ι N p k)
  · rw [localTest,on s _ _ h]
    exact cut_write b hb s.pos s.unit (s.nn _) (zero_le_one.trans (s.range _).inner)
      (by omega) (on_set s p e _ u h) ha
  · rw [localTest,off s _ _ h]
    let D := (fun z => z*(coords b s.t).anti a) '' (coords b s.t).axes U
    have he : ∀ z ∈ D, InSpace s.sym (top b z) := by
      rintro _ ⟨z,hz,rfl⟩
      exact support_center b s.t (support_set s p e _ u) ha _ hz
    obtain ⟨W,hW,hw⟩ := unrestricted_write b hb he 0
    exact ⟨_,hW,fun z hz => hw ⟨_,hz,rfl⟩⟩

lemma restore (u : (cluster s p e).good k U) (ha : a ∈ (coords b s.t).lower '' U)
    {W : Set b.space} (w : (localTest s p b k).cloud.good (height ι H (n+1) p) W) :
    (cluster s p e).good (k+1) (output b s.t W a (baseOf b s.t U)) := by
  apply (good_iff s p e _ _).mpr
  constructor
  · have hl : ∀ x ∈ baseOf b s.t U, supported s.sym x := by
      rintro _ ⟨x,hx,rfl⟩
      exact support_lower (support_set s p e _ u x hx)
    exact support_restore b s.t (read_support s b hb _ w) hl ha
  intro hv
  have le := level_mono ι N p (Nat.le_succ k)
  have hu := s.live_mono le hv
  rw [localTest,on s _ _ hu] at w
  have hg := restore_cut b hb s.pos s.unit (s.nn _) (zero_le_one.trans (s.range _).inner)
    (by omega) (on_set s p e _ u hu) ha w
  exact larger_set hg s.pos.le (s.rad_mono le) (paid s p k (Nat.le_of_succ_le e)).restore

theorem at_vertex (u : (cluster s p e).good k U) (ha : a ∈ (coords b s.t).lower '' U) :
    (coords b s.t).AtVertex (test s p e b hb) k U a (height ι H (n+1) p) (localTest s p b k) where
  labels i v :=
    rename s b hb _ _ le_rfl (r:=0) (l:=0) (by
      rw [amount_zero,amount_zero];exact start_ge s p n k) v
  returns i v :=
    rename s b hb _ _ (level_mono ι N p (Nat.le_succ k))
      (r:=height ι H (n+1) p) (l:=0)
      ((paid s p k (Nat.le_of_succ_le e)).labels.trans_eq (amount_zero _).symm) v
  center := center s p e b hb u ha
  restore W w := ⟨_,restore s p e b hb u ha w,fun _ hz _ hy => includes b hz hy⟩

end HaefligerThurston.Fourier.Center.Plan
