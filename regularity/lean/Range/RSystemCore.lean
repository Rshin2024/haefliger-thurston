import Range.PDescent
import Range.GFlag
import Range.BAtom
import Range.BCuts

/-! # The coefficient diagram for a spatial partition

The identity and composition checks only use the chart equalities on the
compact source. Individual faces respect every mixed-chain condition. -/
noncomputable section
namespace HTRange.R
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {p n r B : ℕ}

lemma Cuts.mixed_face {L : Model} {ι : Type} (C : Cuts L ι)
    {m} (i : Fin (m+2)) {x : L.A} (hx : C.Mixed x) :
    C.Mixed (faceLin L m i x) := by
  intro a
  rw [← faceLin_map, hx a, map_zero]

/-- Build the coefficient system from the action of static charts on labels. -/
def systemOfPush (hB : 0 < B) (D : Geo.ArrowData p n r B)
    {W : Shape p B → Set (Set (E n))}
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (M : Marks)
    (push : ∀ {s t : Shape p B}, Arrow s t → Model.Map (Z n r M (D.K s)) (Z n r M (D.K t)))
    (push_id : ∀ (s : Shape p B) {k} (x : (Z n r M (D.K s)).obj k),
      (push (Arrow.id s)).f x = x)
    (push_comp : ∀ {s t u : Shape p B} (a : Arrow s t) (b : Arrow t u)
      {k} (x : (Z n r M (D.K s)).obj k),
      (push b).f ((push a).f x) = (push (a.trans b)).f x) : System p B where
  D s := Z n r M (D.K s)
  Y := Z n r M Set.univ
  hB := hB
  push := push
  push_id s x := by
    apply Model.on_gen (f := (push (Arrow.id s)).linear) (g := AddMonoidHom.id _)
    intro k y
    rw [Model.Map.linear_gen, push_id s y]
    rfl
  push_comp a b x := by
    apply Model.on_gen (f := (push (a.trans b)).linear)
      (g := (push b).linear.comp (push a).linear)
    intro k y
    rw [AddMonoidHom.comp_apply, Model.Map.linear_gen, Model.Map.linear_gen,
      Model.Map.linear_gen, push_comp a b y]
  mixed s := {x | ((A.P s).cuts r M).Mixed x}
  mixed_face := by
    intro s m i x _ hx
    exact ((A.P s).cuts r M).mixed_face i hx

end HTRange.R
