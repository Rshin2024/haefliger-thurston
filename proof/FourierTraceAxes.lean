import FourierTraceWidth
/-!
# Assigned integer frequencies at every age obey one subexponential bound
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {a : Bootstrap.Seed t (Round.Frame ι)} {i j r : ℕ} {g : Lifts ι}

open Assembly.Rates
lemma growth (Q : Round.Plan ι t) : 4<t.κ := by
  have h : 4 ≤ Q.p+3 := by have := Q.below;omega
  have a : 4 ≤ 2^Q.D*(Q.p+3) := h.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have b : 4 ≤ Round.widthExponent Q.p Q.count Q.D :=
    (a.trans (Nat.le_add_left _ _)).trans (le_max_right _ _)
  exact lt_of_le_of_lt ((by exact_mod_cast b : (4:ℝ) ≤ Round.widthExponent Q.p Q.count Q.D).trans
    Q.growth) t.dlt

lemma Levels.monotone {f : Family J t} (L : Levels f) (e : 4<t.κ) (a : J) :
    Monotone (fun i => L.weight.val (a,i)) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (le_mul_of_one_le_left (L.positive (a,i)).le (by linarith : 1 ≤ t.κ/4)).trans
    (L.lower (a,i))


namespace Trace
variable {Q : Round.Plan ι t} {q : Row J} (u : Trace Q J)

def Empty (u : Trace Q J) :=
  ∀ j, ∀ i, (u.seed j).start.payload.axes i = ∅

theorem assigned (h : u.Empty) (q : Row J) (a : (u.frame q).index) {v : ι→ℤ}
    (e : v∈(u.frame q).axes a) :
    ∃ i<q.2, ‖v‖ ≤ nominal (u.family.H (q.1,i)) (Q.n+2) := by
  obtain ⟨ν,i⟩ := q
  let R := u.path ν
  change (R.stage i).payload.index at a
  change v∈(R.stage i).payload.axes a at e
  induction i with
  | zero =>
    change ∃ i<0, _
    have h₀ : ∀ a, (R.stage 0).payload.axes a = ∅ := by rw [R.start];exact h _
    rw [h₀] at e;exact False.elim (Finset.notMem_empty _ e)
  | succ i ih =>
    revert a
    rw [←R.step_eq i]
    intro a e
    change v ∈ Scope.labels (R.stage i).payload.axes (Tower.radius ((u.seed ν).view (R.stage i)) i) Q.n a at e
    rcases Finset.mem_union.mp e with t|t
    · obtain ⟨j,g,f⟩ := ih _ t
      exact ⟨j,Nat.lt_succ_of_lt g,f⟩
    · have hH : (R.tower.H i:ℝ) = (Tower.radius ((u.seed ν).view (R.stage i)) i).val :=
        congrArg Nat.cast (((u.seed ν).sameAt R.stage R.start i).H)
      refine ⟨i,Nat.lt_succ_self i,?_⟩
      change ‖v‖ ≤ nominal (R.tower.H i) (Q.n+2)
      rw [hH]
      exact (Q.basis _ _ _).size Q.n le_rfl _ _ t

lemma expense_radius (q : Row J) : log (u.family.H q:ℝ) ≤ expense u.family q :=
  le_add_of_nonneg_left (add_nonneg (log_nonneg (by linarith [u.family.pos q]))
    ((u.family.X q.1).wnn q.2))

theorem axis_cost (h : u.Empty) (L : Levels u.family) :
    ∃ K : Row J→ℝ, Assembly.Rates.Cost L.weight.val K ∧
      ∀ q a, ∀ i∈(u.frame q).axes a, ‖i‖ ≤ K q := by
  obtain ⟨C,hC,e⟩ := L.slack
  let M := ((Q.n+2-1:ℕ):ℝ)
  refine ⟨fun q => M * exp (L.weight.val q+C),
    ⟨M*exp C,1,by unfold M;positivity,zero_le_one,fun q => ?_⟩,?_⟩
  · dsimp only
    rw [one_mul,add_comm,exp_add,mul_assoc]
  · intro q a v hv
    obtain ⟨j,hj,ht⟩ := u.assigned h q a hv
    have hi := L.monotone (growth Q) q.1 hj.le
    have hh := ((u.expense_radius (q.1,j)).trans (e _)).trans (add_le_add_left hi C)
    have hp : (0:ℝ)<u.family.H (q.1,j) := zero_lt_one.trans_le ((u.family.X _).H_ge _)
    exact ht.trans (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hp).mp hh) (Nat.cast_nonneg _))

end Trace

end HaefligerThurston.Fourier.Tower
