import FiniteDirect.CylinderPlot
import FiniteDirect.CylinderRead
import FiniteDirect.RecoveryRead

/-!
# The prescribed germs at the two ends of the cylinder

Hold one active view fixed. Its inverse computes both the glued motion
restricted to the end face and the given motion on that face. The two
face parameters and the spatial argument are free to vary jointly.
-/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k : ℕ}

/-- Restriction to either end recovers the input on each incident facet
as a joint germ at every point of its diagonal. -/
theorem plot_face {u : Family n k} {d : FramedCover n m (X k)}
    {b : Buffer d} {D : Registry b} {S : Cylinder.Sheet u D} {T : Motion n k}
    (hT : ∀ x, S.LocalMotion x T) (c : Bool) (i : Fin (k+2)) (a : Δ k) :
    Plaque.Here (data T (sideFace c i)) (rep (u c i)) a 0 := by
  let f := sideFace c i
  let x := f a
  obtain ⟨j,hj⟩ := Sheet.active_index b x
  obtain ⟨g,hg⟩ := S.view_pair hj
  let L : Δ k × Δ k × Model n → Inputs n k := fun p => (f p.1,f p.2.1,p.2.2)
  have hL : Continuous L :=
    (f.continuous.comp continuous_fst).prodMk
      ((f.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  have he : Tendsto L (𝓝 (a,a,0)) (𝓝 (x,x,0)) := hL.tendsto _
  have h₀ := he.eventually (S.forced hj hg (hT x))
  have h₁ := forced_along hg ((end_tends x).comp he) (Recovery.rep_tends (u c i) a)
    (q := fun p => S.view x j (coord (L p).1,(L p).2.2))
    (S.reads c j (facePoint i a) hj i a rfl)
  filter_upwards [h₀,h₁] with p hp hq
  exact hp.trans hq.symm

/-- The same endpoint identity in the quotient of transverse germs,
independently of the proof used to certify the restricted data. -/
theorem end_cell {u : Family n k} {d : FramedCover n m (X k)}
    {b : Buffer d} {D : Registry b} {S : Cylinder.Sheet u D} {T : Motion n k}
    (hT : ∀ x, S.LocalMotion x T) (c : Bool) (i : Fin (k+2))
    (hv : Box.Valid (center n) (data T (sideFace c i))) :
    ofData (center n) (data T (sideFace c i)) hv = u c i := by
  refine Eq.trans ?_ (ofData_rep (u c i))
  apply ofData_eq.mpr
  intro a z hz
  have he : z = 0 := Set.mem_singleton_iff.mp hz
  subst z
  exact plot_face hT c i a

end FiniteDirect.Recovery.Cylinder
