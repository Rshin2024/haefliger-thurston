import PathsBatchSquare

/-! The integral total complex of the fixed carrier, with unrestricted
locally finite arrays. The concrete marked array gives a boundary in
this complex. The slotwise marking and price estimates are separate. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def chain (n : ℕ) : AddSubgroup (B.Station → Bundle ι) where
  carrier := {f | ∀ d, f d ∈ (W ι).slot B.height n d}
  zero_mem' := fun _ => AddSubgroup.zero_mem _
  add_mem' := fun h k d => AddSubgroup.add_mem _ (h d) (k d)
  neg_mem' := fun h d => AddSubgroup.neg_mem _ (h d)

lemma grade_of_height (d : B.Station) (w : B.height d ≤ n) (f : B.Station → Bundle ι)
    (h : f ∈ B.chain n) : f d ∈ (W ι).grade (n-B.height d) := by
  have e : f d ∈ (W ι).slot B.height n d := h d
  rwa [Left.slot,ite_eq_left w] at e

lemma zero_of_height (d : B.Station) (w : n < B.height d) (f : B.Station → Bundle ι)
    (h : f ∈ B.chain n) : f d=0 := by
  have e : f d ∈ (W ι).slot B.height n d := h d
  rw [Left.slot,ite_eq_right (not_le.mpr w)] at e
  exact AddSubgroup.mem_bot.mp e

lemma cut_grade (i : I) (S : Finset ↥(B.run i).carrier) (f : B.Station → Bundle ι)
    (h : f ∈ B.chain n) : B.cut i S f ∈ (W ι).totalGrade (B.run i).height n := by
  apply sum_mem
  intro q _ v
  by_cases e : v=q.val
  · rw [e,Finsupp.single_eq_same];exact h ⟨i,q⟩
  rw [Finsupp.single_eq_of_ne e];exact AddSubgroup.zero_mem _

lemma down (f : B.Station → Bundle ι) (h : f ∈ B.chain n) : B.step f ∈ B.chain (n-1) := by
  rintro ⟨i,u⟩
  rw [B.local_step i u f _ (B.cut_held i (B.around i u) f)
    (fun _ a => (B.cut_at _ _ _ a).symm)]
  exact (W ι).run_grade _ (B.cut_grade i _ f h) u.val

lemma bottom (f : B.Station → Bundle ι) (h : f ∈ B.chain 0) : B.step f=0 := by
  funext d
  obtain ⟨i,u⟩ := d
  rw [B.local_step i u f _ (B.cut_held i (B.around i u) f)
    (fun _ a => (B.cut_at _ _ _ a).symm),Left.run_bottom _ _ (B.cut_grade i _ f h)]
  rfl

def complex : Assembly.Complex (B.Station → Bundle ι) where
  chain := B.chain
  d := B.step
  down _ _ := B.down _
  sq _ _ _ := B.step_square _

lemma value_grade : B.value ∈ B.chain (Q.d+1) := by
  rintro ⟨i,q⟩
  exact (B.run i).layer_degree ((B.run i).level q.val) q.val

theorem seed_boundary : B.seed ∈ B.complex.bounds Q.d :=
  ⟨_,B.value_grade,B.boundary⟩

theorem seed_cycle : B.seed ∈ B.complex.cycles Q.d :=
  B.complex.bounds_le Q.d B.seed_boundary

end HaefligerThurston.Paths.Batch
