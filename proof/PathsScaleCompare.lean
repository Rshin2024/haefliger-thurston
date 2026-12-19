import PathsScale

/-! Uniform comparability for directed matches. Weights on arbitrary
packets are pulled back exactly. Both the extension from the source and
the extension to the target are relabelings in the placement sense. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
open Placement.Linear (Relabel Rows)

lemma compare {x y w C : ℝ} (c : 1≤C) (h : 0≤w) (e : x≤C*y) : x+w≤C*(y+w) := by
  rw [mul_add]
  exact add_le_add e (le_mul_of_one_le_left h c)

theorem costs (e : B.Event) :
    s.weight.val (B.src e) ≤ Weight.factor b^Q.d * s.weight.val (B.dst e) ∧
    s.weight.val (B.dst e) ≤ Weight.factor b^Q.d * s.weight.val (B.src e) := by
  have c := one_le_pow₀ (n:=Q.d) (Weight.factor_one (growth Q))
  exact ⟨compare c (s.nonneg _) (B.costs e).1,compare c (s.nonneg _) (B.costs e).2⟩

theorem comparable {d : B.Station} {p : B.Place} (h : B.touches d p) :
    s.weight.val d ≤ factor Q * s.placeWeight.val p ∧
    s.placeWeight.val p ≤ factor Q * s.weight.val d := by
  have c : 1≤factor Q := one_le_pow₀ (Weight.factor_one (growth Q))
  have g : d.1 = B.owner p := h.1
  change B.packet.weight.val d + s.α d.1 ≤ factor Q * (B.placeWeight.val p+s.α (B.owner p)) ∧
    B.placeWeight.val p + s.α (B.owner p) ≤ factor Q * (B.packet.weight.val d+s.α d.1)
  rw [g]
  exact ⟨compare c (s.nonneg _) (B.comparable h).1,compare c (s.nonneg _) (B.comparable h).2⟩

def put (f : U → B.Station) (h : Function.Injective f) :
    Relabel (s.take f h.tendsto_cofinite) s.weight where
  slot := ⟨f,h⟩
  bound := ⟨1,zero_lt_one,fun _ => by rw [one_mul];exact le_rfl⟩

def forward (f : U → B.Event)
    (a : Function.Injective (B.src ∘ f)) (d : Function.Injective (B.dst ∘ f)) :
    Relabel (s.take (B.src ∘ f) a.tendsto_cofinite) s.weight where
  slot := ⟨B.dst ∘ f,d⟩
  bound := ⟨_,pow_pos (Weight.factor_pos (growth Q)) Q.d,fun i => (s.costs (f i)).2⟩

variable (j : Color ι Q.d m)

def startWeight := s.take (B.fromLane j) (B.fromLane_inj j).tendsto_cofinite
def finishWeight := s.take (B.toLane j) (B.toLane_inj j).tendsto_cofinite

def inLane : Relabel (s.startWeight j) s.weight :=
  s.put (B.fromLane j) (B.fromLane_inj j)

def outLane : Relabel (s.startWeight j) s.weight :=
  s.forward (fun i : B.Lane j => i.val) (B.fromLane_inj j) (B.toLane_inj j)

lemma comparable_lane (i : B.Lane j) :
    (s.startWeight j).val i ≤ Weight.factor b^Q.d * (s.finishWeight j).val i ∧
    (s.finishWeight j).val i ≤ Weight.factor b^Q.d * (s.startWeight j).val i :=
  s.costs i.val

def toFinish : Relabel (s.startWeight j) (s.finishWeight j) where
  slot := Function.Embedding.refl _
  bound := ⟨_,pow_pos (Weight.factor_pos (growth Q)) Q.d,fun i => (s.comparable_lane j i).2⟩

def toStart : Relabel (s.finishWeight j) (s.startWeight j) where
  slot := Function.Embedding.refl _
  bound := ⟨_,pow_pos (Weight.factor_pos (growth Q)) Q.d,fun i => (s.comparable_lane j i).1⟩

lemma source_fast : Dominates (B.startPacket j).low (s.startWeight j).val := s.take_fast _ _

lemma finish_fast : Dominates (B.finishPacket j).low (s.finishWeight j).val := s.take_fast _ _

lemma target_fast : Dominates (B.finishPacket j).low (s.startWeight j).val := by
  intro M h
  have hp := pow_pos (Weight.factor_pos (growth Q)) Q.d
  filter_upwards [s.finish_fast j (M*Weight.factor b^Q.d) (by positivity)] with i hi
  rw [mul_assoc] at hi
  exact (mul_le_mul_of_nonneg_left (s.comparable_lane j i).1 h.le).trans hi

end HaefligerThurston.Paths.Batch.Scale
