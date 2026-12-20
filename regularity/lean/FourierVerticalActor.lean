import FourierVerticalNarrow
/-!
# Actual packet actors satisfy both the vertical and placement interfaces
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open HaefligerThurston.Paths
open scoped Diagram
variable {J : Type} [DecidableEq ι] [Nonempty ι]
    {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
    {L : Tower.Levels τ.family} {t l b' : ℕ} {R : Gauge.Rates}
    {P : Paths.Packet τ L t R l b' I}
    {u : ∀ i, (P.run i).Key} {k : I→Paths.Manual.Symbol ι}

variable {g : I→Point r→Lifts ι} {A₀ : Screen P P.key} {B₀ : Screen P u}
namespace Offer

variable (h : Offer P u k r g) (A₀ : Screen P P.key) (B₀ : Screen P u)
include h

lemma start (i : I) : Preserves (P.compression i) B₀.stage.reserved := by
  rw [B₀.reserve i]
  have w := (P.certified i).preserves
  have b := ((P.certified i).edge (h.used i)).smaller
  exact ⟨fun j a => w.coord j (b a),fun z e =>
    w.along z (fun j v => e j (fun r => v (b r)))⟩

lemma finish (i : I) : Preserves ((P.run i).compress (u i)) B₀.stage.reserved := by
  rw [B₀.reserve i]
  exact ((P.certified i).next (h.used i)).preserves

lemma retained (i : I) : Preserves (ratioOf P u i) B₀.stage.reserved := by
  constructor
  · intro j e z
    change P.compression i (((P.run i).compress (u i)).symm z) j=_
    rw [(h.start B₀ i).forward _ e,(h.finish B₀ i).coord _ e]
  intro v e
  change P.compression i (((P.run i).compress (u i)).symm v)=_
  rw [(h.finish B₀ i).along _ e,(h.start B₀ i).fixed e]

lemma deck (i : I) (s : Point r) (z v : Space ι)
    (d : v∈Lattice (standard ι)) (f : ∀ j∉B₀.stage.reserved, v j=0) :
    physical P u g i s (z+v)=physical P u g i s z+v := by
  have e : ∀ x, action (g i s) (v+x)=v+action (g i s) x := action_deck _ ⟨v,d⟩
  rw [add_comm z,physical_value,physical_value,map_add,(h.start B₀ i).along v f,e,map_add,
    (h.finish B₀ i).fixed f,add_comm]

lemma margin (i : I) (s : Point r) (z : Space ι) (j : ι) (e : j∈B₀.stage.reserved) :
    |physical P u g i s z j-z j|≤A₀.stage.gap-B₀.stage.gap := by
  have a := h.forward i s z
  have v := congrArg (fun x : Space ι => x j) a
  change (physical P u g i s z-ratioOf P u i z) j =
    ((P.run i).compress (u i)) (displacement (g i s) z) j at v
  rw [PiLp.sub_apply,(h.retained B₀ i).forward _ e,(h.finish B₀ i).forward _ e] at v
  rw [v,←Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (((Tame.size (g i s) 1 z).value).trans
    ((h.small i s).trans (h.gain A₀ B₀ i)))

def actor [Nonempty I] : Actor P.weight A₀.stage B₀.stage r where
  link := h.chart A₀ B₀
  g := physical P u g
  L := ratioOf P u
  regular := h.regular
  preserves := h.retained B₀
  deck := h.deck B₀
  margin := h.margin A₀ B₀
  scalar i := by
    obtain ⟨_,_,_,_,_,_,w⟩ := (P.certified i).event_frame (h.used i)
    exact ⟨_,Real.exp_pos _,fun _ e => ⟨w.ratio_on e,Spectral.direction w e⟩⟩
  passive := h.spatial
  narrow := ⟨P.witness,h.narrow⟩

theorem placement [Nonempty I] : (h.actor A₀ B₀).Placement := by
  refine ⟨h.positive,h.small_after,P.witness,fun n => ?_⟩
  obtain ⟨C,e⟩ := h.projected n
  exact ⟨C,fun i => e i (AffinePlot.last r)⟩

end Offer

end HaefligerThurston.Fourier.Vertical
