import Range.LChart

/-! Transport of integral filling along an inverse pair of chart maps. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

/-- A right inverse on simplices suffices to transport a filling. -/
theorem fill_model_retract {L N : Model} {j : ℕ}
    (F : Model.Map L N) (G : Model.Map N L)
    (hFG : ∀ {k : ℕ} (x : N.obj k), F.f (G.f x) = x)
    (h : Fill L j) : Fill N j := by
  have hr (x : N.A) : F.linear (G.linear x) = x := by
    apply Model.on_gen (f := F.linear.comp G.linear) (g := AddMonoidHom.id N.A)
    intro k a
    rw [AddMonoidHom.comp_apply, G.linear_gen, F.linear_gen, hFG]
    rfl
  apply (N.complex.vanishes j).mpr
  intro x hx
  have hb := (L.complex.vanishes j).mp h (G.chain.onCycles j hx)
  have hy := F.chain.onBounds j hb
  change F.linear (G.linear x) ∈ N.complex.bounds j at hy
  rwa [hr] at hy

/-- Pull a cycle back to the filled open set and push a primitive forward.
The reversed chart gives the right-inverse formula on the target. -/
theorem fill_openEquiv {n r j : ℕ} {M : Marks} {U V : Set (E n)}
    (F : OpenEquiv r U V) (h : Fill (Z n r M U) j) : Fill (Z n r M V) j :=
  fill_model_retract (zOpen M F) (zOpen M F.symm) (fun x => zOpen_inv M F.symm x) h

end HTRange
