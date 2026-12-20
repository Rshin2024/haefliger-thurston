import Pair.MxInterface
import Pair.MxWeakProd
import Pair.MxTie
import Pair.MxMass
import Pair.MxActorLaws
import Pair.MxChange
import Pair.MxBandLimit
import Pair.MxDense
import Pair.MxBumpTransfer
import Pair.MxJac

/-! The compact model for the scalar probe construction. -/
noncomputable section
namespace HTPair
open MeasureTheory Metric Mx

/-- The group, the support radius, and the analytic sequence are arbitrary.
The same natural-number ultrafilter is used for every continuous test. -/
theorem marked_exists {d : Shape} {G : Type} [Group G] [Countable G]
    {x : E d} {r β amp L : ℝ} (w : WAnalytic x r β amp L)
    (hβ : 0 < β) (hL : 1 ≤ L)
    (a : G →* Maps d) (ha : ∀ g, uniformD (a g))
    (R : ℝ) (hs : ∀ g m, Critical.Shift.Supported (closedBall (0 : E d) R) (a g m))
    (hx : closedBall x r ⊆ closedBall (0 : E d) R) :
    Nonempty (Marked d G a w.N w.G R) := by
  choose C _ h using fun g => actor_bound (ha g)
  have hC : ∀ g m z, ‖fderiv ℝ (a g m : E d → E d) z‖ ≤ C g :=
    fun g m z => (h g m z).1
  let : MeasurableSpace (Space d C) := borel _
  let : BorelSpace (Space d C) := ⟨rfl⟩
  have hc := sample_cont w a hC ha
  obtain ⟨μ,hμ,hw⟩ := weak_limit w.N w.npos R (sample w a hC) hc
  obtain ⟨hpos, hmul, hone, hbound⟩ :=
    actor_laws hw a ha act field act_cont field_cont (act_sample w a hC) (field_sample w a hC)
  have hlaws := tie_laws hw a ha close (fun g j y => (close_bound g j y).2)
    (close_sample w a hC)
  have hbin (g j : G) := binary_of_weak w.hN hc hw (close g j) (close_bound g j)
    (a g) (a j) (close_sample w a hC g j)
  have hA : ∀ᵐ y ∂μ, ∀ b c, close b c y = 1 → field b y = field c y :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
      tie_derivative w.hN hc hw (close b c) (fun y => (close_bound b c y).1)
        (field b) (field c) (field_cont b) (field_cont c)
        (a b) (a c) (ha b) (ha c) (close_sample w a hC b c)
        (field_sample w a hC b) (field_sample w a hC c)
  have hB : ∀ᵐ y ∂μ, ∀ b c, close b c y = 1 → bump b y = bump c y :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
      tie_bump w hL (bump b) (bump c) (close b c) (fun y => (close_bound b c y).1)
        (a b) (a c) (bump_sample w a hC b) (bump_sample w a hC c)
        (close_sample w a hC b c) hw
  have hbin' : ∀ᵐ y ∂μ, ∀ g j, close g j y = 0 ∨ close g j y = 1 :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr (hbin g)
  have hmul' : ∀ᵐ y ∂μ, ∀ g j, field (g*j) y = field g (act j y) * field j y :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr (hmul g)
  have hT : ∀ᵐ y ∂μ, ∀ b c, close b c y = 1 → act b y = act c y := by
    filter_upwards [hlaws, hbin', hA, hB, ae_all_iff.mpr hpos, hmul'] with y hy he h1 h2 hp hm
    exact tied_act y hy.1 hy.2 he h1 h2 hp hm
  exact ⟨{
    Y := Space d C
    μ := μ
    marks := sample w a hC
    T := act
    A := field
    B := bump
    E := close
    T_cont := act_cont
    T_one := act_one
    T_mul := act_mul
    A_cont := field_cont
    T_marks := act_sample w a hC
    A_marks := field_sample w a hC
    B_marks := bump_sample w a hC
    E_marks := close_sample w a hC
    B_bound := bump_bound
    B_support := by
      intro g m z hz
      rw [hs g m z hz]
      exact total_zero w hx m z hz
    B_shift := bump_shift
    E_shift := close_shift
    weak := hw
    weak_prod := weak_prod hw
    approx := approximable_marks (a := a) (α := tuple) tuple_compat tuple_cont tuple_sep
      ha hc (tuple_sample w a hC)
    mass := mass_of_weak w hβ hx (bump 1) (by
      intro m k z
      rw [bump_sample, map_one]
      rfl) hw
    A_pos := hpos
    A_mul := hmul
    A_one := hone
    A_bound := hbound
    change := fun g => change_of_weak (ha g) (hs g) (act_cont g) (field_cont g)
      (act_sample w a hC g) (field_sample w a hC g) hw (hpos g)
    E_binary := hbin
    tie_equiv := hlaws.mono fun _ h => h.1
    tie_left := hlaws.mono fun _ h => h.2
    tie_T := hT
    tie_A := hA
  }⟩

#print axioms marked_exists

end HTPair
