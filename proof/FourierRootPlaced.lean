import FourierRootPrism
/-!
# Startup on a single common tail with exact Euclidean readout and no further unapplied discard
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

open ThinArray
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model (gen red)
open Tower.Light.Samples
variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {α β γ : Weight ℕ} {x : ThinArray.Chains γ D P n}
  {e : (D×P) ≃L[ℝ] Space ι}

open Placement.Linear.Initial (homothety)
open Tower
variable [DecidableEq ι] [Nonempty ι] {s : Placement.Linear.Initial.Stage α β γ}
    (z : (family γ D P).complex.cycles (n+1))
    (a : Tower.Light.Samples.Placement ι s.level (expansion γ) (ThinArray.read (n+1) (data z)) (n+1))

omit [DecidableEq ι] [Nonempty ι] in
theorem readings (k : ℕ) :
    ∀ᶠ j in atTop, ∀ L : Space ι≃L[ℝ]Space ι,
      readBar L (Tail.Bar.proj _ (Light.original a.rows (j+k))) =
      readAt L ((linearMap (expand a.e γ (j+k+a.r))).linear
        ((slots γ D P).eval (bandCycle z).val (j+k+a.r))) := by
  have v := a.recovers (s:=s)
  filter_upwards [(tendsto_add_atTop_nat k).eventually (family_input a.input (Nat.succ_pos n)),
      (tendsto_add_atTop_nat k).eventually
        ((tendsto_add_atTop_nat a.r).eventually (vertex_value z a.e)),
      (tendsto_add_atTop_nat k).eventually v] with j h b e
  intro L
  apply (h L).trans
  change readAt L (lift _ (recover ι (Tail.Bar.proj _ (Light.original a.rows (j+k)))))=_
  rw [recover,e]
  exact b _

theorem placed (hd : n+1≤Fintype.card ι) (extra : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (k : ℕ)
      (w : Seed.Result q (Seed.tail (Seed.tail s.level a.r) k) (Seed.tail (Light.original a.rows) k) a.m)
      (R : Gauge.Rates) (m j₀ : ℕ)
      (B : Paths.Batch w.input.trace w.levels (Paths.budget ι q.plan.d extra) R a.m m ℕ),
      q.plan.d=n+1 ∧ R.small≤ε ∧ B.Good extra ∧
      ∀ i, B.outer i=i+j₀ ∧ B.input i=Light.original a.rows (i+j₀+k) ∧
        w.levels.ρ (Tower.start (B.outer i))=s.level (i+j₀+k+a.r) ∧
        B.evaluateAt (B.root i) (B.seed (B.root i)) =
          readAt (homothety (Space ι) (-s.height (i+j₀+k+a.r)))
            ((linearMap (expand a.e γ (i+j₀+k+a.r))).linear
              ((slots γ D P).eval (bandCycle z).val (i+j₀+k+a.r))) := by
  obtain ⟨q,k,w,d,_,f⟩ := Sheets.Adjust.placed a (Nat.succ_pos n) hd
  let t := Paths.budget ι q.plan.d extra
  have r : Sheets.Adjust.stepCost ι (n+1)≤t := by
    rw [←d]
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ extra)).trans (Paths.budget_room ..)
  obtain ⟨R,m,e,u⟩ := f t r ε he
  obtain ⟨j,B,h,c⟩ := Paths.tail_batch
    (P:=fun j => w.levels.ρ (Tower.start j)=s.level (j+k+a.r) ∧
      ∀ L : Space ι≃L[ℝ]Space ι, readBar L (Tail.Bar.proj _ (Light.original a.rows (j+k))) =
      readAt L ((linearMap (expand a.e γ (j+k+a.r))).linear
        ((slots γ D P).eval (bandCycle z).val (j+k+a.r))))
    w.levels extra (d.le.trans hd) w.input.empty
    ((u.and (readings z a k)).mono (fun _ y => ⟨y.1.1,y.1.2.1,y.2⟩))
  refine ⟨q,k,w,R,m,j,B,d,e,h,fun i => ?_⟩
  obtain ⟨r,h',b,v⟩ := c i
  refine ⟨r,h',r.symm ▸ b,?_⟩
  rw [B.root_value,r,b,h']
  exact v _


end HaefligerThurston.Fourier.Root
