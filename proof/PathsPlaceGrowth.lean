import PathsBatchComplex
import PlaceRelabelPlan

/-! Numbering the physical positions, with one reserved origin at
each outer index and a uniform exponential growth estimate. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def owner (v : B.Place) : I := v.val.1

lemma zero_owner (i : I) : B.owner (B.zero i)=i := rfl
lemma zero_inj : Function.Injective B.zero := fun _ _ e => congrArg B.owner e

lemma origin_unique : Set.InjOn B.owner (Set.range B.zero) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  exact congrArg B.zero e

lemma place_bound (s : Finset B.Place) (q : Row J) (h : ∀ v ∈ s, B.rowOf v=q) :
    s.card ≤ Run.maxSerial τ L m a q.1 q.2+1 := by
  rw [←Finset.card_range (Run.maxSerial τ L m a q.1 q.2+1)]
  apply Finset.card_le_card_of_injOn (fun v => v.val.2.2)
  · intro v hv
    rw [Finset.mem_coe,Finset.mem_range,←h v hv]
    exact Nat.lt_succ_of_le v.property
  exact fun _ e _ g t => B.place_ext ((h _ e).trans (h _ g).symm) t

theorem position_counts : Growth (B.outer ∘ B.owner) B.placeWeight.val := by
  obtain ⟨C,D,c,d,h⟩ := (Run.serial_cost τ L m a).add (Subcost.const L 1)
  refine (Weight.counts L).copies B.rowOf B.placeWeight.val (fun _ => le_rfl) c d ?_
  intro s q t _ e
  have z := B.place_bound s q (fun v hv => (e v hv).1)
  rcases s.eq_empty_or_nonempty with rfl|x
  · simp only [Finset.card_empty,Nat.cast_zero];positivity
  obtain ⟨v,hv⟩ := x
  have w : Weight.val L q ≤ t := by rw [← (e v hv).1];exact (e v hv).2
  exact (Nat.cast_le.mpr z).trans ((h q).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left w d)) c))

theorem place_growth : Growth B.owner B.placeWeight.val := by
  obtain ⟨C,D,c,d,h⟩ := B.position_counts
  refine ⟨C,D,c,d,fun s i t ht e => h s (B.outer i) t ht ?_⟩
  exact fun u hu => ⟨congrArg _ (e u hu).1,(e u hu).2⟩

def code := Numbering.code B.owner B.placeWeight.val (Set.range B.zero)

lemma code_zero (i : I) : B.code (B.zero i)=0 :=
  Numbering.reserved (Set.mem_range_self i)

lemma code_apart {p q : B.Place} (h : B.owner p=B.owner q) (e : p≠q) :
    B.code p+10≤B.code q ∨ B.code q+10≤B.code p :=
  Numbering.separated B.placeWeight.proper B.origin_unique h e

lemma code_cost : Cost B.placeWeight.val (fun p => (B.code p:ℝ)+2) :=
  Numbering.cost B.placeWeight.proper (fun i => (B.placeWeight.positive i).le) B.place_growth _

end HaefligerThurston.Paths.Batch
