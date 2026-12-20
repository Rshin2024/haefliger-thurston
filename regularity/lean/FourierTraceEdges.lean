import FourierTraceComparisons
/-!
# Uniform actor and diameter tests on data for smooth interpolation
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

namespace Trace
variable {Q : Round.Plan ι t} {q : Row J} (u : Trace Q J)


lemma letter (h : g∈u.limits q) : u.Born q g := by
  have he : 1 ≤ 2^Q.D*Q.p := Nat.mul_pos (by positivity) (Nat.zero_lt_of_lt Q.below)
  refine ⟨[(q.2,g)],⟨?_,?_⟩,by simp [elements]⟩
  · intro i
    apply le_trans _ he
    exact List.count_le_length
  · intro e he;rw [List.mem_singleton.mp he];exact h

structure Good (q : Row J) (a b : Actual ι) : Prop where
  projects : (torus ι).ρ (Mix.pick a)=a ∧ (torus ι).ρ (Mix.pick b)=b
  left : u.Born q (Mix.pick a)
  right : u.Born q (Mix.pick b)
  close : Mix.quotient a b ∈ u.limits q

def Valid {I : Type} (q : Row J) (x : Col I (Actual ι)) :=
  ∀ z∈(pack x).support, ∀ a∈z.2.val, ∀ b∈z.2.val, u.Good q a b

lemma valid {I : Type} {x : Col I (Actual ι)}
    (proj : ∀ z∈(pack x).support, ∀ a∈z.2.val, (torus ι).ρ (Mix.pick a)=a)
    (acts : ∀ g∈Age.entries x, u.Born q g) (diff : Age.ratios x ⊆ u.limits q) :
    u.Valid q x := fun z hz a ha b hb =>
  ⟨⟨proj z hz a ha,proj z hz b hb⟩,acts _ ⟨z,hz,a,ha,rfl⟩,acts _ ⟨z,hz,b,hb,rfl⟩,
    diff ⟨z,hz,a,ha,b,hb,rfl⟩⟩

lemma valid_row {i : (u.frame q).index} (hi : i∈(u.frame q).kept) :
    u.Valid q ((u.frame q).X.row i) :=
  u.valid (((u.path q.1).live q.2).data.projects _ hi) (u.differential hi).1 (u.differential hi).2

lemma valid_chain (q : Row J) : u.Valid q (u.frame q).chain :=
  u.valid ((u.path q.1).live q.2).projects
    (fun _ h => u.letter (u.chain q (Or.inl h))) (fun _ h => u.chain q (Or.inr h))

lemma short (h : u.Born q g) : torusGauge g 1 < 1/4 := by
  apply lt_of_le_of_lt (u.active h)
  apply lt_of_le_of_lt (min_le_right _ _)
  have hr : chart (2*Q.z.len Q.D) < 1/2 := by
    rw [chart,div_lt_iff₀ (by positivity)]
    have h₁ := Q.z.one Q.D
    have he : (2:ℝ) ≤ ((2*Q.z.len Q.D:ℕ):ℝ) := by exact_mod_cast (by omega : 2≤2*Q.z.len Q.D)
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith

lemma near {a b : Actual ι} (h : u.Good q a b) (x : Space ι) :
    ‖action (Mix.pick a) x - action (Mix.pick b) x‖ < 1/2 := by
  have ha := (Tame.size (Mix.pick a) 1 x).value.trans_lt (u.short h.left)
  have hb := (Tame.size (Mix.pick b) 1 x).value.trans_lt (u.short h.right)
  rw [AffinePlot.Sheets.displacement,Pi.sub_apply] at ha hb
  rw [←sub_sub_sub_cancel_right (action (Mix.pick a) x) (action (Mix.pick b) x) (id x)]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end Trace

end HaefligerThurston.Fourier.Tower
