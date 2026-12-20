import PathsOfferStart

/-!
# Simultaneous startup with prescribed origin scales

We restrict the outer variables once, retaining every time level of
each chosen tower. The original integer scale and the exact equation
of the packed vertices are kept at the new indexing.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Fourier.Graph Smooth Sheets Filter Real AffinePlot
open Refinement Refinement.Tuples AffinePlot.Sheets
open scoped Classical Diagram Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q ℕ}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}

lemma late_screen (τ : Trace Q ℕ) (t : ℕ) (R : Gauge.Rates) :
    ∀ᶠ i : ℕ in atTop, Adjust.root (Gauge.shrink τ (i,0)) ≤ screen ι Q.d t R :=
  (Adjust.tends.comp (Adjust.family_decay τ)).eventually_le_const (screen_pos ..)

theorem tail_batch {P : ℕ → Prop} {x : ℕ → Normal (Actual ι)}
    (L : Tower.Levels τ.family) (extra : ℕ)
    (d : Q.d ≤ Fintype.card ι) (o : τ.Empty)
    (e : ∀ᶠ i in atTop, Nonempty (Adjust.Output τ i (budget ι Q.d extra) R m a (x i)) ∧ P i) :
    ∃ (w : ℕ) (B : Batch τ L (budget ι Q.d extra) R m a ℕ), B.Good extra ∧
      ∀ i, B.outer i=i+w ∧ B.input i=x (i+w) ∧ P (i+w) := by
  let t := budget ι Q.d extra
  obtain ⟨w,h⟩ := eventually_atTop.mp (e.and (late_screen τ t R))
  have h' (i : ℕ) := h (i+w) (Nat.le_add_left _ _)
  let y (i : ℕ) := Classical.choice (h' i).1.1
  have v : Adjust.stepCost ι Q.d+Paths.reserve Q.d ≤ t :=
    (Nat.le_add_right _ extra).trans (budget_room ..)
  let z (i : ℕ) : Run τ L (i+w) t R m a (x (i+w)) :=
    ⟨y i,v,d,Classical.choice ((y i).positioned L v d)⟩
  let B : Batch τ L t R m a ℕ :=
    ⟨fun i => i+w,fun _ _ h => Nat.add_right_cancel h,fun i => x (i+w),z⟩
  refine ⟨w,B,⟨o,budget_room ..,budget_ready ..,?_⟩,fun i => ⟨rfl,rfl,(h' i).1.2⟩⟩
  intro i
  change (y i).gate.scale 0 ≤ _
  rw [(y i).scale]
  exact (h' i).2

open ThinArray
variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : ThinArray.Weight ℕ} {s : Placement.Linear.Initial.Stage α β γ}
  {x : ThinArray.Chains γ D B n}

theorem placed (a : Light.Samples.Placement ι s.level (Light.Samples.expansion γ) (ThinArray.read n x) n)
    (hn : 0<n) (hd : n≤Fintype.card ι) (extra : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (k : ℕ)
      (w : Seed.Result q (Seed.tail (Seed.tail s.level a.r) k) (Seed.tail (Light.original a.rows) k) a.m)
      (R : Gauge.Rates) (m j₀ : ℕ)
      (T : Batch w.input.trace w.levels (budget ι q.plan.d extra) R a.m m ℕ),
      q.plan.d=n ∧ R.small≤ε ∧ T.Good extra ∧
      ∀ i, T.outer i=i+j₀ ∧ T.input i=Light.original a.rows (i+j₀+k) ∧
        w.levels.ρ (Tower.start (T.outer i))=s.level (i+j₀+k+a.r) ∧
        AffinePlot.Stairs.send (AffinePlot.Stairs.undo (Light.inclusion ι))
          (Tail.Bar.proj _ (T.input i)) =
          Tail.Bar.push (Light.Samples.chart a.e γ (i+j₀+k+a.r))
            (Tail.Bar.proj _ (Light.Samples.raw x (i+j₀+k+a.r))) := by
  obtain ⟨q,k,w,d,_,f⟩ := Adjust.placed a hn hd
  let t := budget ι q.plan.d extra
  have r : Adjust.stepCost ι n≤t := by
    rw [← d]
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ extra)).trans (budget_room ..)
  obtain ⟨R,m,e,u⟩ := f t r ε he
  obtain ⟨j,B,h,t⟩ := tail_batch w.levels extra (d.le.trans hd) w.input.empty u
  refine ⟨q,k,w,R,m,j,B,d,e,h,fun i => ?_⟩
  obtain ⟨r,s,b,v⟩ := t i
  exact ⟨r,s,r.symm ▸ b,by rw [s];exact v⟩

end HaefligerThurston.Paths
