import FourierRootPlaced
import FullSlotPacketBoundary
/-!
# Recovering a literal ordinary filling from a boundary in the reduced ambient group
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open Placement.Linear (ordinary linearMap slots family)
open Placement.Linear.Model (insert_block clean_block clean_d insert_bd baseCone_formula
  baseCone_block insert_extract extract_insert)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cycle (x : AffinePlot.Chain E (n+1)) (hx : Stairs.differential n x=0) :
    reduced x∈(ordinary E).complex.cycles (n+1) := by
  let M := ordinary E
  refine ⟨clean_block (insert_block _),?_⟩
  change M.d (M.clean (M.insert (n+1) x))=0
  have v : M.bd n x=0 := hx
  rw [←clean_d,←insert_bd,v,map_zero,map_zero]

lemma restore_insert (M : Placement.Linear.Model) (x : M.C (n+1)) (hx : M.bd n x=0)
    (e : M.clean (M.insert (n+1) x)∈M.complex.bounds (n+1)) :
    ∃ y, M.bd (n+1) y=x := by
  let z := M.insert (n+1) x
  have g : z∈M.block (n+1) := insert_block x
  have u : M.d z=0 := by
    have v : M.bd n x=0 := hx
    unfold z
    rw [←insert_bd,v,map_zero]
  obtain ⟨w,b,k⟩ := e
  change M.d w = M.clean z at k
  have q := baseCone_formula g
  rw [u,map_zero,add_zero] at q
  have h : M.baseCone z+w∈M.block (n+2) :=
    AddSubgroup.add_mem _ (baseCone_block g) (M.grade_le _ b)
  refine ⟨M.extract (n+2) (M.baseCone z+w),?_⟩
  apply M.insert_injective (n+1)
  rw [insert_bd,insert_extract h,map_add,q,k,sub_add_cancel]

lemma restore_reduced {x : AffinePlot.Chain E (n+1)} (hx : Stairs.differential n x=0)
    (e : reduced x∈(ordinary E).complex.bounds (n+1)) :
    ∃ y, Stairs.differential (n+1) y=x := restore_insert (ordinary E) x hx e

open Tower
variable [DecidableEq ι] [Nonempty ι] {v : Pass.Solution (Prefix.Phase.standard ι)}
    {x : Chain (Space ι) (n+1)} {t : ℕ} {R : Gauge.Rates}

def seed (a : Light.Result v x W v.plan.d t k R δ) :=
  Stairs.liftBar (n+1) (Stairs.send (Stairs.undo (Light.inclusion ι))
    ((translations _).q a.input.origin.x))

theorem seed_closed (a : Light.Result v x W v.plan.d t k R δ) :
    Stairs.differential n (seed a)=0 :=
  (AffinePlot.Sheets.restored (Light.injective ι) a.input.origin.placed).initial.lift_cycle

def ordinaryCycle (a : Light.Result v x W v.plan.d t k R δ) :
    (ordinary (Space ι)).complex.cycles (n+1) :=
  ⟨reduced (seed a),cycle _ (seed_closed a)⟩

theorem seed_bound (a : Light.Result v x W v.plan.d t k R δ)
    (e : (ordinaryCycle a).val∈(ordinary (Space ι)).complex.bounds (n+1)) :
    ∃ y, Stairs.differential (n+1) y=x :=
  Light.reduce a (restore_reduced (seed_closed a) e)


end HaefligerThurston.Fourier.Root
