import PathsEventsMatrix

/-! The positioned boundary as an exact finite sum of ordinary
module columns on every observed destination stage. -/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples Fourier Fourier.Tower Smooth Sheets Assembly.Frame
open Finsupp (single singleAddHom)
open scoped Classical Diagram

namespace Events
variable {I K M A : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

def level (lev : I → ℕ) (q : Index I K) := lev q.2.1

lemma pack_band (lev : I → ℕ) (k : ℕ) (v : Pos.Row Pos.Address (Chain I K M)) :
    pack I K M (Pos.vertical Pos.Address (band (source lev) k 0) v) =
      band (level lev) k 0 (pack I K M v) := by
  apply Finsupp.ext
  intro q
  rw [pack_eval,Pos.vertical_eval,band_zero_iff,band_zero_iff,pack_eval]
  rfl

lemma packed_step {u : Pos.Row Pos.Address (Chain I K M)}
    (h : pack I K M u ∈ held M (live keep)) :
    pack I K M (Pos.step Pos.Address (E.boundary W keep) u) =
      W.run (matrix E keep) (pack I K M u) := by
  rw [run_eq E W keep h,localD,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,unpack_pack]

end Events

namespace Run
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

def visible (u : Z.Site) := Z.source.matrix.keep u.owner
def stage (u : Z.Site) := Z.source.matrix.stage u.owner
def level (q : Z.Key) := Z.stage q.2.1
def height (q : Z.Key) := Events.height (Manual.letters ι) q

def matrix : Matrix (Diagram.shape (Graph.act ι)) Z.height :=
  Events.matrix (Manual.letters ι) Z.visible

def layer (i : ℕ) : Z.Key →₀ Bundle ι := Events.pack _ _ _ (Z.lift.data i)
def start : Z.Key := ([(0,0)],Z.origin,[])
def sourceValue := focus ι (Diagram.orbit _ ((Diagram.Torus.style ι).lift x))

def reach (p : ℕ) := 2*(1*(p+1))

lemma layer_val (i : ℕ) (q : Z.Key) : Z.layer i q = Z.lift.value i q := rfl

lemma layer_live (i : ℕ) : Z.layer i ∈ held (Bundle ι) (Events.live Z.visible) := by
  intro q h
  have v := Z.lift.valid (i:=i) (q:=q) h
  exact ⟨v.tuple,v.legal.1,v.legal.2.1⟩

lemma layer_degree (i : ℕ) : Z.layer i ∈ (W ι).totalGrade Z.height (Q.d+1) := by
  apply each_mem (AddMonoidHom.id _)
  intro q h
  let u : Z.Slot := ⟨i,q,h⟩
  have a : Z.height q + u.degree = Q.d+1 := by
    have e := u.full_degree
    have t := List.length_pos_iff.mpr u.positives
    change u.key.1.length-1+(Manual.letters ι).wt u.key.2+u.degree = _
    omega
  have d : u.value ∈ (W ι).grade u.degree :=
    (Z.lift.labels u.mem).mem _ (fun _ b => Joint.group.grade b)
  exact (W ι).single_grade a d

lemma layer_stage {i : ℕ} {q : Z.Key} (h : q ∈ (Z.layer i).support) : Z.level q=i :=
  (Z.lift.valid (q:=q) h).stage

lemma stage_step (k i : ℕ) :
    Events.pack Z.Site (Manual.Symbol ι) (Bundle ι)
      (Pos.vertical Pos.Address (Z.program.part k)
        (Pos.step Pos.Address Z.program.d (Z.lift.data i))) =
      band Z.level k 0 ((W ι).run Z.matrix (Z.layer i)) := by
  change Events.pack _ _ _ (Pos.vertical Pos.Address (band (Paths.source Z.stage) k 0)
    (Pos.step _ ((Manual.letters ι).boundary (W ι) Z.visible) (Z.lift.data i))) = _
  rw [Events.pack_band,Events.packed_step _ _ _ (Z.layer_live i)]
  rfl

theorem matrix_boundary (k : ℕ) :
    ∑ i ∈ Pos.window (reach Q.d) k, band Z.level k 0 ((W ι).run Z.matrix (Z.layer i)) =
      if k=0 then single Z.start (sourceValue (x:=x)) else 0 := by
  have a := congrArg (Events.pack Z.Site (Manual.Symbol ι) (Bundle ι)) (congrFun Z.boundary k)
  rw [Pos.Stage.boundary_local Z.program _ (Z.lift.cost.projection),map_sum] at a
  change (∑ i ∈ Pos.window Z.program.reach k, _) = _
  simp only [← Z.stage_step]
  refine a.trans ?_
  rw [Pos.Stage.seed,Pos.Stage.place,Pos.Stage.initial]
  split
  · exact Events.pack_one _ _ _
  rw [Finsupp.single_zero,map_zero]

theorem sum_boundary (k : ℕ) :
    ∑ i ∈ Pos.window (reach Q.d) k,
      ∑ q ∈ Z.lift.used i, band Z.level k 0
        ((W ι).run Z.matrix (single q (Z.lift.value i q))) =
      if k=0 then single Z.start (sourceValue (x:=x)) else 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (Z.matrix_boundary k)
  intro i _
  exact (each_sum (Z.layer i) ((band Z.level k 0).comp ((W ι).run Z.matrix))).symm

end Run
end HaefligerThurston.Paths
