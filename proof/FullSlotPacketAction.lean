import FullSlotPacketShuffled
import FullSlotPacketBatch

/-!
# Every controlled signed column intertwines a physical actor with its shuffle action
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
open Refinement.Tuples (Terms)

variable {ι I V : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m r k N b : ℕ}
  {X Y : Stage ι I} {a : Weight I} (u : Actor a X Y r) (i : I)

namespace View

variable {K : I → Slot.Chart ι N b} (H : View X K)
  {W : Witness a} (C : Spectral.Compression W K)
  {d : I → ℝ} {A : ℕ → ℝ} {z : I → Sheets.Bundle ι} {flags : I → List ι}
  {M : Graph.Model ι (Fin (r+1))} {g : Point r → Lifts ι} {R : Space ι ≃L[ℝ] Space ι}
  (hh : ∀ t, (torus ι).ρ (g t) = Graph.sample M id t)
  (l : ∀ t, torusGauge (g t) 1 ≤ Graph.band N/8)
  (f : ∀ t z, u.g i t z = R (action (g t) ((C.map i).symm z)))

include H hh l f in
theorem follow_source (h : Slot.Size W N A d ι)
    (t : ∀ j, Terms (Stage.admissible (K j) (d j) A n) m (Source.unpack ι _ (z j)))
    (e : ∀ j, z j ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (hs : ∀ j, Sheets.memberOf (flags j) (z j)) :
    Slot.Develop.read Y.anchor R
      ((Diagram.diagonal (Graph.act ι) (Set ι)).left.act (Color.draw M) (z i)) =
      u.follow i (output X C z i) := by
  obtain ⟨P,Q,⟨x⟩,⟨y⟩,q⟩ := realizes C h t e hs
  have he : z i = Source.pack ι _ (FiniteSlot.Occurrences.pair (Stage.represented n)
      (fun k => P k i) (fun k => Q k i)) := by
    rw [q,Source.restored (e _)]
  rw [output,he,FiniteSlot.Occurrences.pair,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_sub,Stage.represented,Source.pack_of]
  exact congrArg₂ (· - ·) (compatible u i H (x j) hh l f) (compatible u i H (y j) hh l f)

end View

lemma allowance_band (N : ℕ) : allowance N ≤ Graph.band N/8 :=
  div_le_self (width_pos _).le (one_le_pow₀ (n:=2) (by linarith : (1:ℝ)≤N+2))

namespace Screen

variable {J : Type} {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p}
  {τ : Tower.Trace Q J} {L : Tower.Levels τ.family}
  {t w b' : ℕ} {R : Gauge.Rates} {P : Paths.Packet τ L t R w b' I}
  (S : Screen P P.key) (d : Rates.Dominates P.low a.val)
  {v : ∀ i, (P.run i).Key} {b : I → Paths.Manual.Symbol ι}
  {g : I → Point r → Lifts ι}
  (F : Actor a S.stage Y r)

theorem follow_value (hs : P.Small)
    (ht : Sheets.Adjust.stepCost ι Q.d + Paths.reserve Q.d < t)
    (hr : Paths.Offer.Ready Q.d t)
    (hg : Paths.Offer.Presents P v b r g) (hf : F.g = physical P v g) (i : I) :
    Slot.Develop.read Y.anchor ((P.run i).compress (v i))
      ((Sheets.W ι).act ((Paths.Manual.letters ι).atom (b i)) (values P i)) =
      F.follow i (S.output d (values P) i) := by
  obtain ⟨M,_,eq,ev⟩ := hg i
  rw [eq]
  have l (s) := (ev.bounded s).small.trans ((Paths.Offer.small hr R).2.trans
    (allowance_band Q.d))
  have h (s) (z) : F.g i s z =
      (P.run i).compress (v i) (action (g i s) (((P.frameAt d).map i).symm z)) := by
    rw [hf]
    rfl
  have m (j) : Terms (Saved (P.gate j) (Sheets.Adjust.stepCost ι Q.d + Paths.reserve Q.d)
      (P.stage j) (P.label j).walls (Q.d+1-S.name.height.val))
      (Paths.Launch.incidence ι Q.d w * Paths.Joint.size ι) (values P j) := by
    rw [S.height j]
    exact (P.run j).common_terms _
  exact View.follow_source F i S.view (P.frameAt d) ev.covers l h (size d hs)
    (unpacked P ht (by omega) m) (fun j => (m j).mem _ (fun _ e => Single.genuine e))
    (fun j => (P.run j).value_marked _)

end Screen
end HaefligerThurston.Fourier.Vertical
