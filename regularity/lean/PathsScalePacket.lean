import PathsScaleRows

/-!
# Physical readings and genuine actors at the chosen assembly weight

All derivatives of the parameter variation were already controlled
at the faster geometric level. Thus the same raw actor works for every
proper weight dominated by that level.
-/

noncomputable section
namespace HaefligerThurston.Paths.Packet
open Fourier Fourier.Tower Fourier.Vertical Smooth AffinePlot AffinePlot.Sheets
open Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram RealInnerProductSpace

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (P : Packet τ L t R m a I) {w : ThinArray.Weight I} (d : Dominates P.low w.val)

def reweight : ThinArray.Witness w := ⟨P.low,P.witness.nonneg,d⟩

def frameAt : Spectral.Compression (P.reweight d) P.chart where
  map := P.compression
  preserves := P.frame.preserves
  direct := P.frame.direct
  inverse := P.frame.inverse
  narrow := P.frame.narrow

theorem readingAt (a : P.Small)
    (F : I → Graph.Color.Palette ι (Set ι) (Fin (n+1)))
    (h : ∀ i, Graph.Color.Fits (P.gate i) (P.stage i) t (P.label i) (F i)) :
    Nonempty (Spectral.Reading (P.frameAt d) P.scale (envelope ι Q.d t R) F) :=
  Spectral.charted (P.frameAt d) P.gate P.rates P.stage a P.rapid h

variable {P} {u : ∀ i, (P.run i).Key} {k : I → Manual.Symbol ι} {g : I → Point r → Lifts ι}
  (h : Fourier.Vertical.Offer P u k r g)
  (X : Screen P P.key) (Y : Screen P u)
include h

lemma variationAt : ThinArray.Extension (P.reweight d) (fun i t =>
    displacement (Fourier.Vertical.motion g i t)) := by
  obtain ⟨v,vh,e⟩ := h.variation
  exact ⟨v,⟨vh.smooth,vh.norm⟩,e⟩

include d in
lemma regularAt : Fourier.Vertical.Regular w (ratioOf P u) (physical P u g) := by
  have z := h.regular
  refine ⟨z.direct,z.reverse,z.bounded,z.valid,P.reweight d,?_⟩
  simp_rw [physical_relative]
  have a : Rapid.Moderate (P.reweight d).val
      (fun i => ‖((P.run i).compress (u i)).toContinuousLinearMap‖) := by
    refine ⟨fun _ => norm_nonneg _,1,0,zero_le_one,le_rfl,fun i => ?_⟩
    rw [zero_mul,Real.exp_zero,one_mul]
    exact ((P.certified i).next (h.used i)).contraction.1
  exact Fourier.Slot.push_series (F:=fun i t => (Fourier.Vertical.motion g i t).val)
    _ a h.moderate (variationAt d h)

def actorAt [Nonempty I] : Actor w X.stage Y.stage r where
  link := h.chart X Y
  g := physical P u g
  L := ratioOf P u
  regular := regularAt d h
  preserves := h.retained Y
  deck := h.deck Y
  margin := h.margin X Y
  scalar := (h.actor X Y).scalar
  passive := h.spatial
  narrow := ⟨P.reweight d,h.narrow⟩

theorem placementAt [Nonempty I] : (actorAt d h X Y).Placement := by
  refine ⟨h.positive,h.small_after,P.reweight d,fun n => ?_⟩
  obtain ⟨C,e⟩ := h.projected n
  exact ⟨C,fun i => e i (AffinePlot.last r)⟩

end HaefligerThurston.Paths.Packet
