import FourierPassEnter
/-!
# A complete finite preliminary run from the current measured state
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Paired
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {α : Bootstrap.Parameters}
  {Q₀ : Round.Plan ι α}
  {seed : Bootstrap.Seed α (Round.Frame ι)} {st : Bootstrap.Stage (Round.Frame ι)}
  {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}

namespace Fits
variable (w : Fits u) (start : Q₀.Start seed) (hz : m=0 → st=seed.start)
  (v : Q₀.live seed m st) (ok : (seed.view st).Ready m)

include w start hz v ok

lemma actors (h : u.Clock (now seed m)) (s : ℕ) (e : s<Q₀.d)
    (i : st.payload.index) (hi : i∈st.payload.kept) :
    Terms (Prelim.Actor st.payload.h (↑st.payload.kept) i
      (u.mid (now seed m) α.r₀ (allowance st) s)
      (u.inputs (now seed m) α.r₀ (allowance st) s)
      (u.near (now seed m) α.r₀ (allowance st) (s+1))
      (u.prep (now seed m) α.r₀ (allowance st) s))
      st.payload.localWidth (st.payload.X.row i) := by
  have f := u.transition h (allowance_ge st) w.minimum e
  rw [←mul_one st.payload.localWidth]
  apply active_map (P:=Scope.piece) (fun _ hx => hx) (v.data.width i hi) (AddMonoidHom.id _)
  intro a ha _
  have h₀ := w.row start hz v ok hi ha
  have d := full_mem (full_grade (st.payload.X.homogeneous i)) ha
  have dr := Age.Rule.pin_drop (st.payload.X.small i) ha
  have l := List.length_pos_iff.mpr a.2.property.1
  exact Terms.single ⟨_,v.data.closed i hi a ha,a.2.val.length-1,by omega,_,
    by omega,f.single _ h₀,f.pair _ h₀,rfl⟩

theorem run (h : u.Clock (now seed m)) :
    ∃ r : Prelim.Run u.deck st.payload.X (↑st.payload.kept) st.payload.localWidth
      (u.inputs (now seed m) α.r₀ (allowance st) 0),
      r.input = u.inputs (now seed m) α.r₀ (allowance st) ∧
      r.near = u.near (now seed m) α.r₀ (allowance st) := by
  choose read hread using u.readers h (allowance_ge st) w.minimum
  let r : Prelim.Run u.deck st.payload.X (↑st.payload.kept) st.payload.localWidth
      (u.inputs (now seed m) α.r₀ (allowance st) 0) := {
    input := u.inputs (now seed m) α.r₀ (allowance st)
    mid := u.mid (now seed m) α.r₀ (allowance st)
    near := u.near (now seed m) α.r₀ (allowance st)
    prep := u.prep (now seed m) α.r₀ (allowance st)
    read := read
    relax := fun _ e => u.advance_low h (allowance_ge st) e
    keep := fun _ e => u.advance_pair h (allowance_ge st) e
    hold := fun _ e => u.before h (allowance_ge st) e
    rows := fun s e i hi _ => w.actors start hz v ok h s e i hi
    tests := fun s n e => hread s n e }
  exact ⟨r,rfl,rfl⟩

theorem preliminary (h : u.Clock (now seed m)) :
    let B := Prelim.Run.cost u.deck st.payload.localWidth st.payload.width
    let V := u.inputs (now seed m) α.r₀ (allowance st) 0
    ∃ (w z : Col st.payload.index (Actual ι)) (A : Finset (Actual ι × Actual ι)),
      Terms (Prelim.Centered st.payload.h (↑st.payload.kept) (Q₀.d+1) Q₀.d V) B w ∧
      Terms ((Prelim.graph A).couple (↑st.payload.kept) st.payload.h Q₀.d) B z ∧
      classes (st.payload.chain - st.payload.X.d w) = classes z ∧
      A.card ≤ (Q₀.d+1)*B ∧ ↑A ⊆ u.near (now seed m) α.r₀ (allowance st) 0 := by
  obtain ⟨r,hr,hq⟩ := w.run start hz v ok h
  have f := w.enter start hz v ok h
  rw [←hr] at f
  obtain ⟨w,z,A,hw,hz,e,_,g,c⟩ := r.preliminary f v.closed
  rw [hq] at c
  exact ⟨w,z,A,hw,hz,e,g,c⟩

end Fits

end HaefligerThurston.Fourier.Tower.Pass
