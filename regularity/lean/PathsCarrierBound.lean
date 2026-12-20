import PathsCarrier

/-!
# Incidence and growth of the fixed horizontal carrier

The finite horizontal closure preserves bounded incidence and
polynomial stage prices. In particular the choice of weight precedes
every change of vertical representatives.
-/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Fourier Fourier.Tower Smooth Sheets Assembly
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

def debt (ι : Type) [Fintype ι] (p m : ℕ) :=
  Pos.Stage.globalBill (Launch.radius ι p) (Launch.incidence ι p m) + 1

def multiplicity (ι : Type) [Fintype ι] (p m : ℕ) := debt ι p m * branch ι p
def span (p : ℕ) := (p+1)*p

lemma active_of_mem {i : ℕ} {q : Z.Key} (e : q∈Z.lift.used i) : Z.Active q := by
  right
  rw [value,Z.layer_stage (i:=i) (q:=q) e]
  exact (Z.lift.used_iff _ _).mp e

lemma active_incident : Assembly.Incidence Z.touch {q | Z.Active q} (debt ι Q.d m) := by
  intro p
  let r := Pos.window (Launch.radius ι Q.d) p.1
  let f (i : ℕ) := (Z.lift.used i).filter (fun q => p∈q.1)
  refine ⟨insert Z.start (r.biUnion f),?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_biUnion_le.trans (Z.incidence p r)) _)
  intro q h g
  rcases h with h|b
  · exact Finset.mem_insert.mpr (.inl h)
  have a := (Z.lift.used_iff _ _).mpr b
  have v := (Slot.valid (Z:=Z) ⟨_,_,a⟩).serials p g
  exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨_,Pos.in_window.mpr v.1.symm,Finset.mem_filter.mpr ⟨a,g⟩⟩))

lemma union_count {s : Finset Z.Key} (h : ∀ q ∈ s, Z.Active q) :
    (s.biUnion (Z.descendants (Q.d+1))).card ≤ s.card * branch ι Q.d := by
  calc
    _ ≤ ∑ q ∈ s, (Z.descendants (Q.d+1) q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ s, branch ι Q.d := Finset.sum_le_sum fun q g =>
      descendants_count (h q g).eligible _
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

theorem bounded_incidence :
    Assembly.Incidence Z.touch Z.carrier (multiplicity ι Q.d m) := by
  intro p
  obtain ⟨s,b,h⟩ := Z.active_incident p
  let u := s.filter Z.Active
  have a : u.card ≤ debt ι Q.d m := (Finset.card_filter_le ..).trans b
  refine ⟨u.biUnion (Z.descendants (Q.d+1)),(Z.union_count (s:=u)
    (fun _ g => (Finset.mem_filter.mp g).2)).trans (Nat.mul_le_mul_right _ a),?_⟩
  rintro q ⟨v,w,t⟩ e
  exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr
    ⟨h _ w ((descendant w.eligible t).2.1.subset e),w⟩,t⟩

def maxAt (τ : Trace Q J) (L : Tower.Levels τ.family) (m a : ℕ) (ν : J) (i : ℕ) :=
  Light.ceiling (fun q => Count.total τ L m a q.1 q.2) (ν,i+span Q.d)

def expense (τ : Trace Q J) (L : Tower.Levels τ.family) (m a : ℕ) (ν : J) (i : ℕ) :=
  ((2*span Q.d+1)*maxAt τ L m a ν i + 1)*branch ι Q.d

def seeds (i : ℕ) := insert Z.start ((Pos.window (span Q.d) i).biUnion Z.lift.used)

def stageSet (i : ℕ) := ((Z.seeds i).biUnion (Z.descendants (Q.d+1))).filter (fun q => Z.level q=i)

lemma stageSet_mem {q : Z.Key} {i : ℕ} :
    q ∈ Z.stageSet i ↔ q∈Z.carrier ∧ Z.level q=i := by
  rw [stageSet,Finset.mem_filter]
  constructor
  · rintro ⟨s,e⟩
    obtain ⟨u,a,f⟩ := Finset.mem_biUnion.mp s
    refine ⟨⟨u,?_,f⟩,e⟩
    rcases Finset.mem_insert.mp a with h|h
    · exact .inl h
    obtain ⟨j,_,k⟩ := Finset.mem_biUnion.mp h
    exact Z.active_of_mem k
  rintro ⟨⟨u,a,f⟩,rfl⟩
  refine ⟨Finset.mem_biUnion.mpr ⟨u,Finset.mem_insert.mpr ?_,f⟩,rfl⟩
  rcases a with h|e
  · exact .inl h
  exact .inr (Finset.mem_biUnion.mpr ⟨Z.level u,
    Pos.in_window.mpr (descendant (Active.eligible (.inr e)) f).2.2.symm,
    (Z.lift.used_iff _ _).mpr e⟩)

lemma seeds_size (i : ℕ) :
    (Z.seeds i).card ≤ (2*span Q.d+1)*maxAt τ L m a ν i + 1 := by
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ j ∈ Pos.window (span Q.d) i, (Z.lift.used j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Pos.window (span Q.d) i, maxAt τ L m a ν i := by
      apply Finset.sum_le_sum
      intro j e
      exact (Z.count j).trans (Finset.le_sup (f:=Count.total τ L m a ν)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Pos.in_window.mp e).2)))
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Pos.window_size _ _)

lemma stage_bound (i : ℕ) : (Z.stageSet i).card ≤ expense τ L m a ν i := by
  have hc : ∀ q∈Z.seeds i, Z.Active q := by
    intro q e
    rcases Finset.mem_insert.mp e with e|e
    · exact .inl e
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp e
    exact Z.active_of_mem h
  exact (Finset.card_filter_le ..).trans ((Z.union_count hc).trans
    (Nat.mul_le_mul_right _ (Z.seeds_size i)))

lemma expense_price (τ : Trace Q J) (L : Tower.Levels τ.family) (m a : ℕ) :
    Subcost L (expense τ L m a) :=
  (((Subcost.const L _).mul ((Count.total_price τ L m a).ceiling.later (span Q.d))).add
    (Subcost.const L 1)).mul (Subcost.const L _)

end HaefligerThurston.Paths.Run
