import FiniteDirect.CylinderTraceEnd

/-!
# Simultaneous transfer of boundary traces to the cylinder

Both end traces now use the labels of the same cylinder atlas. The affine
formula produces a globally defined field of the prescribed joint order
and recovers the two whole ambient formulas at times zero and one.
-/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n k l : ℕ}

def timeJoin (f : Bool → View n k) : CV n k :=
  fun p => (1 - p.1.1) • f false (p.1.2,p.2) + p.1.1 • f true (p.1.2,p.2)

lemma timeJoin_regular (f : Bool → View n k)
    (hf : ∀ c, ContDiff ℝ FiniteDirect.order (f c)) :
    ContDiff ℝ FiniteDirect.order (timeJoin f) := by
  let τ := fun p : Space k × Model n => p.1.1
  let p := fun p : Space k × Model n => (p.1.2,p.2)
  have ht : ContDiff ℝ FiniteDirect.order τ := contDiff_fst.comp contDiff_fst
  have hp : ContDiff ℝ FiniteDirect.order p :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  exact ((contDiff_const.sub ht).smul ((hf false).comp hp)).add
    (ht.smul ((hf true).comp hp))

omit [FiniteDirect.Regularity] in
lemma timeJoin_end (f : Bool → View n k) (c : Bool) :
    endview (timeJoin f) c = f c := by
  funext p
  cases c <;> simp [endview,timeJoin,level]

omit [FiniteDirect.Regularity] in
lemma timeJoin_coord (f : Bool → View n k) (c : Bool) (x : Edge k) (z : Model n) :
    timeJoin f (coord (inc c x),z) = f c (x.val.val,z) :=
  congrFun (timeJoin_end f c) (x.val.val,z)

/-- The original covers at the two ends can have different cardinalities.
Their agreement data is used independently until interpolation. -/
theorem lift_ends {m : Bool → ℕ} {d : ∀ c, FramedCover n (m c) (Edge k)}
    {D : FramedCover n l (X k)} {u : Family n k}
    (t : ∀ c, Trace (u c) (d c) (d c).U) (h : ∀ c, Match c (d c) D) (b : Buffer D) :
    Nonempty (Lift u D b) := by
  let s (c : Bool) := Classical.choice (Match.end_trace (t c) (h c) b)
  let f (a : IX l) (c : Bool) := (s c).φ a
  refine ⟨⟨fun a => timeJoin (f a),fun a => timeJoin_regular _ (fun c => (s c).smooth a),
    ?_,?_,?_,?_⟩⟩
  · intro c a x hx
    rw [timeJoin_end]
    exact (s c).reads a x hx
  · intro c a x hx
    rw [timeJoin_coord]
    exact (s c).value a x hx
  · intro c a x hx
    rw [show (fun z => timeJoin (f a) (coord (inc c x),z)) =
        (fun z => f a c (x.val.val,z)) from funext (timeJoin_coord (f a) c x)]
    exact (s c).frame a x hx
  intro c a i x ha hi g hg
  filter_upwards [(s c).change a i x ha hi g hg] with p hp
  rw [timeJoin_coord,timeJoin_coord]
  exact hp

#print axioms lift_ends

end FiniteDirect.Recovery.Cylinder
