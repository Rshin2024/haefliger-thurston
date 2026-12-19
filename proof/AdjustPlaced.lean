import AdjustCommon

/-! Prescribed levels and exact recovered vertices of a simultaneous
array survive the whole height adjustment. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Tower Filter Real AffinePlot.Sheets
open Refinement Refinement.Tuples Localize ThinArray
open scoped Diagram Classical Topology
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {m n p k t : ℕ}
  {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : Weight ℕ} {s : Placement.Linear.Initial.Stage α β γ}
  {x : ThinArray.Chains γ D B n}
  {q : Pass.Solution (Prefix.Phase.standard ι)}
  {z : ℕ → Normal (Actual ι)} {R : Gauge.Rates} {l : ℕ → ℕ}

lemma to_case (w : Seed.Result q l z m) (h : 0<q.plan.d)
    (e : stepCost ι q.plan.d ≤ t) (j : ℕ)
    (a : Light.Prepared (w.input.entry j).trace R q.plan.d t)
    (b : Light.ExactInput a.gate m (z j)) :
    Nonempty (Case w.input.trace j t R m (z j)) :=
  Case.build (Light.at_entry w j a) (w.bounds j) b h ((Nat.le_add_right _ _).trans e)
    rfl (fun _ => rfl)

open Light.Samples

theorem placed (a : Light.Samples.Placement ι s.level (expansion γ) (ThinArray.read n x) n)
    (hn : 0<n) (hd : n≤Fintype.card ι) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (k : ℕ)
      (w : Seed.Result q (Seed.tail (Seed.tail s.level a.r) k) (Seed.tail (Light.original a.rows) k) a.m),
      q.plan.d=n ∧ quantitative w.input.trace w.levels a.m ∧
      ∀ t, stepCost ι n≤t → ∀ ε : ℝ, 0<ε →
      ∃ (R : Gauge.Rates) (M : ℕ), R.small≤ε ∧ ∀ᶠ j in atTop,
        Nonempty (Output w.input.trace j t R a.m M (Light.original a.rows (j+k))) ∧
        w.levels.ρ (Tower.start j)=s.level (j+k+a.r) ∧
        AffinePlot.Stairs.send (AffinePlot.Stairs.undo (Light.inclusion ι)) (Tail.Bar.proj _ (Light.original a.rows (j+k))) =
          Tail.Bar.push (chart a.e γ (j+k+a.r)) (Tail.Bar.proj _ (raw x (j+k+a.r))) := by
  obtain ⟨q,k,w,y,b,g⟩ := a.screen hn hd
  refine ⟨q,k,w,y,b,?_⟩
  intro t e ε he
  have h : stepCost ι q.plan.d≤t := by rw [y];exact e
  have h' : 0<q.plan.d := y.symm ▸ hn
  obtain ⟨R,f,c⟩ := g t ((Sheets.enough ι _).trans ((Nat.le_add_right _ _).trans e)) ε he
  have d := c 1 one_pos
  have v : ∀ᶠ j in atTop, Nonempty (Case w.input.trace j t R a.m
      (Seed.tail (Light.original a.rows) k j)) := by
    filter_upwards [d] with j r
    obtain ⟨z,_,u,_⟩ := r
    exact to_case w h' h j z u
  obtain ⟨R',M,eq,z⟩ := common h' h v
  refine ⟨R',M,eq.trans_le f,?_⟩
  filter_upwards [d,z] with j r u
  obtain ⟨_,_,_,_,l,t⟩ := r
  exact ⟨u,l,t⟩

end HaefligerThurston.Sheets.Adjust
