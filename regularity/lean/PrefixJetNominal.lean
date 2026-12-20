import PrefixTaylorHomogeneous
import EvaluationFaithful
/-!
# Nominal graded fields and closure of their operations

We separate the time degree N from the nominal radius. A member of the
formal group is encoded by grades 1 through N-1, each a smooth periodic
real field supported in its prescribed frequency cube.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m N : ℕ}
    {t H h R : ℝ} {J K : Jet ι}

omit [DecidableEq ι] in
lemma represented_self (ht : 0≤t) (hr : 0≤R) (u : Effective t H h R N J) :
    Represents t H h R N J (omega (total t N J)) := by
  refine ⟨u,fun x => ?_⟩
  rw [sub_self,norm_zero];positivity

theorem uniform_effective (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ b : ℕ, ∀ t H h R, Range t H h R → ∀ (J K : Jet ι),
      Effective t H h R (n+2) J → Effective t H h R (n+2) K →
      Effective t H h (R^b) (n+2) (bch n J K) ∧
      ∀ v : Space ι, (∀ a ∈ Ico 1 (n+2), Torus.Invariant v (J a) ∧ Torus.Invariant v (K a)) →
        ∀ a, Torus.Invariant v (bch n J K a) := by
  have u := Pair.first ι n
  have w := Pair.second ι n
  obtain ⟨B,hB,h⟩ := (u.vector.combined w.vector n).effective
  obtain ⟨b,hb⟩ := hB.bound
  refine ⟨b,fun t H h₀ R e J K hJ hK => ?_⟩
  have hr : 0 ≤ R := by linarith [e.large]
  let p : Pair ι n := ⟨t,H,h₀,R,e,J,K,omega (total t (n+2) J),omega (total t (n+2) K),
    represented_self e.pos.le hr hJ,represented_self e.pos.le hr hK⟩
  have he := (h p).enlarge e.pos.le (hb p)
  rw [unpack_bch] at he
  exact ⟨he,fun v hv a => product_symmetry u w p a v hv⟩

structure Nominal (H : ℝ) (N : ℕ) (J : Jet ι) : Prop where
  layer : ∀ a ∈ Ico 1 N, Cube (a*H) (J a)
  outside : ∀ a ∉ Ico 1 N, J a = 0

omit [DecidableEq ι] in
lemma effective_nominal (u : Effective t H h R N J) (e : ∀ a ∉ Ico 1 N, J a = 0) :
    Nominal H N J := ⟨u.layer,e⟩

omit [DecidableEq ι] in
lemma grades_out (N : ℕ) (U : TimeField ι) (a : ℕ) (ha : a ∉ Ico 1 N) :
    grades N U a = 0 := by rw [grades,ite_eq_right ha]

namespace Nominal

omit [DecidableEq ι] in
lemma zero (ι : Type) [Fintype ι] (N : ℕ) (H : ℝ) :
    Nominal H N (0:Jet ι) := ⟨fun _ _ => Cube.zero _ _,fun _ _ => rfl⟩

omit [DecidableEq ι] in
lemma regular (u : Nominal H N J) (a : ℕ) : Regular (J a) := by
  by_cases ha : a ∈ Ico 1 N
  · exact (u.layer a ha).toRegular
  · rw [u.outside a ha];exact Regular.zero ι

omit [DecidableEq ι] in
lemma neg (u : Nominal H N J) : Nominal H N (-J) := by
  constructor
  · intro a ha
    rw [Pi.neg_apply,←zero_sub]
    exact (Cube.zero ι _).sub (u.layer a ha)
  · intro a ha;rw [Pi.neg_apply,u.outside a ha,neg_zero]

lemma bounded (u : Nominal H N J) : ∃ B, ∀ a ∈ Ico 1 N, ∀ i k, ‖modes (J a) i k‖ ≤ B := by
  choose v hv using fun a => (u.regular a).per.bound (u.regular a).smooth.continuous
  obtain ⟨B,hB⟩ := ((Ico 1 N).finite_toSet.image v).bddAbove
  exact ⟨B,fun a ha i k => (modes_bound (F:=J a) (hv a) i k).trans (hB ⟨a,ha,rfl⟩)⟩

omit [DecidableEq ι] in
lemma effective (u : Nominal H N J)
    (h : ∀ a ∈ Ico 1 N, ∀ i k, ‖modes (J a) i k‖ ≤ R) :
    Effective 1 H H R N J := by
  refine ⟨fun a _ => u.regular a,fun i a ha => ⟨h a ha i,fun k _ => ?_,(u.layer a ha).vanish i⟩⟩
  rw [one_pow,one_mul];exact h a ha i k

lemma mul (hH : 1 ≤ H) (u : Nominal H (n+2) J) (w : Nominal H (n+2) K) :
    Nominal H (n+2) (bch n J K) := by
  obtain ⟨A,hA⟩ := u.bounded
  obtain ⟨B,hB⟩ := w.bounded
  let R := max (max H 2) (max A B)
  have e : Range 1 H H R := ⟨zero_lt_one,le_rfl,hH,le_rfl,
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
  have h₁ := u.effective (R:=R) (fun a ha i k =>
    (hA a ha i k).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h₂ := w.effective (R:=R) (fun a ha i k =>
    (hB a ha i k).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ := ((uniform_effective ι n).choose_spec _ _ _ _ e _ _ h₁ h₂).1
  exact effective_nominal h₃ (grades_out _ _)

end Nominal

lemma canonical_nominal (n : ℕ) (t : ℝ) (hH : 0 ≤ H) (g : Torus.Field ι) :
    Nominal H (n+2) (Taylor.canonical n t H g) := by
  constructor
  · intro a ha
    rw [Taylor.canonical,encode,ite_eq_left ha]
    exact synth_cube (by positivity) (shell_real t H _ a)
  · intro a ha
    rw [Taylor.canonical,encode,ite_eq_right ha]

end HaefligerThurston.Prefix.Graded
