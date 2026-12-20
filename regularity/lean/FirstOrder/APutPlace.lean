import FirstOrder.APlace

/-! Pulling back all data of a placement along an injection of columns. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport Filter

variable {n : ℕ} {I D T : Type}

/-- Keep only the specified columns, without changing their charts or activity. -/
def Place.restrict (L : Place n I T) (e : D ↪ T) : Place n I D where
  c i d := L.c i (e d)
  l i d := L.l i (e d)
  P z := L.P (z.1, e z.2)
  active i d := L.active i (e d)
  hl i d := L.hl i (e d)
  hP z := L.hP (z.1, e z.2)
  sep i _ _ h := L.sep i (e.injective.ne h)
  bdd i := by
    obtain ⟨R,hR⟩ := L.bdd i
    exact ⟨R, fun d => hR (e d)⟩
  small ε hε := by
    have inj : Function.Injective (fun z : I × D => (z.1, e z.2)) := by
      intro a b h
      exact Prod.ext (congrArg (@Prod.fst I T) h) (e.injective (congrArg (@Prod.snd I T) h))
    exact inj.tendsto_cofinite.eventually (L.small ε hε)

lemma Place.restrict_ball (L : Place n I T) (e : D ↪ T) (i : I) (d : D) :
    (L.restrict e).ball i d = L.ball i (e d) := rfl

lemma Place.restrict_chart (L : Place n I T) (e : D ↪ T) (i : I) (d : D) :
    (L.restrict e).chart i d = L.chart i (e d) := rfl

end HTFirst.A
