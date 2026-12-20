import FiniteDirect.RelationsTraceEnd

/-!
# Simultaneous transfer to finitely many marked boundary copies

The axis of a marked copy selects the corresponding ambient formula
exactly. Its label set need not have the same cardinality as any other.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable {ι J : Type} [Fintype ι] {n k : ℕ}

def axisJoin (f : ι → View n k) : CV J ι n k :=
  fun p => ∑ i, p.1.2.1 i • f i (p.1.2.2,p.2)

lemma axisJoin_end (f : ι → View n k) (c : ι) :
    endview (axisJoin (J:=J) f) c = f c := by
  classical
  funext p
  change ∑ i, axis c i • f i p = f c p
  rw [Finset.sum_eq_single c]
  · rw [axis_self, one_smul]
  · exact fun i _ h => by rw [axis_ne h,zero_smul]
  · simp

lemma axisJoin_coord {B : Board J ι k} (f : ι → View n k) (c : ι)
    (x : Edge k) (z : Model n) :
    axisJoin f (coord (inc B c x),z) = f c (x.val.val,z) :=
  congrFun (axisJoin_end (J:=J) f c) (x.val.val,z)

variable [FiniteDirect.Regularity] [Fintype J]

lemma axisJoin_regular (f : ι → View n k)
    (hf : ∀ c, ContDiff ℝ FiniteDirect.order (f c)) :
    ContDiff ℝ FiniteDirect.order (axisJoin (J:=J) f) := by
  let τ := fun p : Space J ι k × Model n => p.1.2.1
  let p := fun p : Space J ι k × Model n => (p.1.2.2,p.2)
  have ht : ContDiff ℝ FiniteDirect.order τ :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hp : ContDiff ℝ FiniteDirect.order p :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  exact ContDiff.sum (fun i _ => ((contDiff_apply ℝ ℝ i).comp ht).smul ((hf i).comp hp))

/-- All ends lift using the board labels. Interpolation only happens
after agreeing with each original trace in the prescribed germs. -/
theorem lift_ends {B : Board J ι k} {m : ι → ℕ} {d : ∀ c, FramedCover n (m c) (Edge k)}
    {l : ℕ} {D : FramedCover n l (X B)} {u : Family ι n k}
    (t : ∀ c, Trace (u c) (d c) (d c).U) (h : ∀ c, Match B c (d c) D) (b : Buffer D) :
    Nonempty (Lift B u D b) := by
  let s (c : ι) := Classical.choice (Match.end_trace (t c) (h c) b)
  let f (a : IX l) (c : ι) := (s c).φ a
  refine ⟨⟨fun a => axisJoin (f a),fun a => axisJoin_regular _ (fun c => (s c).smooth a),
    ?_,?_,?_,?_⟩⟩
  · intro c a x hx
    rw [axisJoin_end]
    exact (s c).reads a x hx
  · intro c a x hx
    rw [axisJoin_coord]
    exact (s c).value a x hx
  · intro c a x hx
    rw [show (fun z => axisJoin (f a) (coord (inc B c x),z)) =
        (fun z => f a c (x.val.val,z)) from funext (axisJoin_coord (B:=B) (f a) c x)]
    exact (s c).frame a x hx
  intro c a i x ha hi g hg
  filter_upwards [(s c).change a i x ha hi g hg] with p hp
  rw [axisJoin_coord,axisJoin_coord]
  exact hp

#print axioms lift_ends

end FiniteDirect.Recovery.Relations
