import PathsIncomingSum

/-!
# The full boundary at all stations and its finite matching formula
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def root (i : I) : B.Station := ⟨i,(B.run i).start,(B.run i).root_inside⟩

lemma root_inj : Function.Injective B.root := fun _ _ h => congrArg Sigma.fst h
lemma root_height (i : I) : B.height (B.root i)=0 := rfl
lemma root_stage (i : I) : B.stage (B.root i)=0 := (B.run i).level_start
lemma root_first (i : I) : B.first (B.root i)=B.zero i := rfl
lemma root_flags (i : I) : B.flags (B.root i)=[] := (B.run i).start_empty

def seed (d : B.Station) : Bundle ι :=
  Finsupp.single (B.run d.1).start (Run.sourceValue (x:=B.input d.1)) d.2.val

lemma seed_root (i : I) : B.seed (B.root i) = Run.sourceValue (x:=B.input i) :=
  Finsupp.single_eq_same

lemma seed_else {d : B.Station} (h : d≠B.root d.1) : B.seed d=0 :=
  Finsupp.single_eq_of_ne (fun w => h (Sigma.ext rfl (heq_of_eq (Subtype.ext w))))

def diagonal : (B.Station → Bundle ι) →+ (B.Station → Bundle ι) where
  toFun f d := sign _ (B.height d) ((W ι).d (f d))
  map_zero' := by funext d;simp
  map_add' _ _ := by funext d;simp

def step := B.diagonal + B.eventMap

theorem incoming_boundary (d : B.Station) :
    sign _ (B.height d) ((W ι).d (B.value d)) +
      (∑ e ∈ B.incoming d, B.fire e (B.value (B.src e))) = B.seed d := by
  obtain ⟨i,u⟩ := d
  rw [←B.eventMap_apply,B.incoming_transition]
  exact (B.run i).event_boundary _

theorem boundary : B.step B.value=B.seed := funext B.incoming_boundary

def laneMap (j : Color ι Q.d m) :=
  (B.leg.gather (Set.univ ∩ Assembly.fiber B.color j)).comp B.copies

lemma lane_apply (j : Color ι Q.d m) (f : B.Station → Bundle ι) (i : B.Lane j) :
    B.laneMap j f (B.toLane j i) =
      signed j • (W ι).act ((Manual.letters ι).atom (B.laneSymbol j i)) (f (B.fromLane j i)) := by
  refine (B.leg.reindex (B.leg_finite.mono Set.inter_subset_left)
    (B.partition.choose_spec j).2.1 (i:=i.val) ⟨trivial,i.property⟩ (B.copies f)).trans ?_
  rw [←B.signed_lane j i]
  rfl

lemma lane_else (j : Color ι Q.d m) (f : B.Station → Bundle ι)
    {d : B.Station} (h : d∉Set.range (B.toLane j)) :
    B.laneMap j f d=0 := by
  rw [laneMap,AddMonoidHom.comp_apply,Leg.gather_apply]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨⟨_,a⟩,p⟩ := (B.leg.mem_inputs (B.leg_finite.mono Set.inter_subset_left) e d).mp he
  exact False.elim (h ⟨⟨e,a⟩,p⟩)

variable [Fintype (Color ι Q.d m)]

lemma partition_events (f : B.Station → Bundle ι) :
    B.eventMap f = ∑ j : Color ι Q.d m, B.laneMap j f :=
  B.leg.partition B.leg_finite B.color (B.copies f)

theorem matching_boundary :
    B.diagonal B.value + (∑ j : Color ι Q.d m, B.laneMap j B.value) = B.seed := by
  rw [←B.partition_events];exact B.boundary

end HaefligerThurston.Paths.Batch
