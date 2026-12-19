import PathsOfferBase

/-!
# Realization of every event family on genuine lifted plots

Alongside the analytic offer we record the actual directed word and
the identity of its normalized arrow symbol. The finite-slot validity
comes directly from the original legs, before any high-order estimates
on the combined word are needed.
-/

noncomputable section
namespace HaefligerThurston.Paths.Offer
open Filter Real Fourier Fourier.Graph Fourier.Tower Smooth Localize
open AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples
open scoped Classical Diagram ContDiff RealInnerProductSpace

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r : ℕ} {R : Gauge.Rates}
  (P : Packet τ L t R m a I) (u : ∀ i, (P.run i).Key)
  (k : I → Manual.Symbol ι)

def scale (i : I) := (P.gate i).scale (P.stage i-Q.d)

lemma scale_rapid : Assembly.Rates.Rapid P.witness.val (scale P) := by
  have h : Assembly.Rates.Dominates (τ.family.T ∘ P.coord) P.witness.val := by
    intro C hC
    filter_upwards [P.proper.eventually (L.dominated C hC)] with i hi
    exact (mul_le_mul_of_nonneg_left (P.low_le i) hC.le).trans hi
  have b := Fourier.Slot.shifted (τ:=τ) (q:=P.coord) (W:=P.witness) h
    (r:=fun i => P.stage i-Q.d) (k:=Q.d) (fun i => by change P.stage i ≤ _;omega)
    18 (by decide)
  have e : scale P = fun i => Gauge.shrink τ ((P.coord i).1,P.stage i-Q.d)^((18:ℕ):ℝ)⁻¹ := by
    funext i
    rw [scale,Packet.gate,(P.run i).source.scale,Sheets.Adjust.root]
    norm_num;rfl
  rw [e];exact b

def Presents (r : ℕ) (g : I → Point r → Lifts ι) :=
  ∀ i, ∃ F : Model ι (Fin (r+1)),
    (P.run i).book.Route (P.run i).source.gate
      (Launch.owner (P.key i)) (Launch.owner (u i)) F ∧
    (Manual.letters ι).atom (k i)=Color.draw F ∧
    Actual ((P.label i).directions : Set _) (rates Q.d t R) (scale P i) F (g i)

lemma present (h : Ready Q.d t)
    (used : ∀ i, (u i,k i)∈((P.run i).events (P.key i)).support)
    (degree : ∀ i, (Manual.letters ι).degree (k i)=r) :
    ∃ g, Presents P u k r g := by
  have a (i) :
      ∃ (g : Point r → Lifts ι) (F : Model ι (Fin (r+1))),
        (P.run i).book.Route (P.run i).source.gate
          (Launch.owner (P.key i)) (Launch.owner (u i)) F ∧
        (Manual.letters ι).atom (k i)=Color.draw F ∧
        Actual ((P.label i).directions : Set _) (rates Q.d t R) (scale P i) F g := by
    obtain ⟨_,_,w,z⟩ := (P.certified i).moves (used i)
    rw [degree i] at w z
    have c := (P.certified i).bound
    obtain ⟨F,g,b,e,d⟩ := word (by omega) h w
    rw [(P.run i).source.rates] at d
    exact ⟨g,F,b,e,d⟩
  choose g F f using a
  exact ⟨g,fun i => ⟨_,f i⟩⟩

variable {P u k} {g : I → Point r → Lifts ι}

lemma Presents.bounded (e : Presents P u k r g) (i : I) (s : Point r) :
    Gauge.Actor ((P.label i).directions : Set _) (rates Q.d t R) (g i s) :=
  (e i).choose_spec.2.2.bounded s

lemma Presents.extension (e : Presents P u k r g) (h : Ready Q.d t) :
    ThinArray.Extension P.witness (fun i s => AffinePlot.Sheets.displacement
      (Fourier.Vertical.motion g i s)) := by
  have v (i) : Fourier.Slot.small (scale P i) (Gauge.normCost ι (twice (rates Q.d t R)) r)
      (fun s => (Fourier.Vertical.motion g i s).val) :=
    based (e i).choose_spec.2.2 (small h R).1
  exact Fourier.Slot.extension v (Gauge.norm_nn _ _ _) (scale_rapid P)

lemma Presents.offer (e : Presents P u k r g) (h : Ready Q.d t)
    (used : ∀ i, (u i,k i)∈((P.run i).events (P.key i)).support)
    (degree : ∀ i, (Manual.letters ι).degree (k i)=r) :
    Fourier.Vertical.Offer P u k r g where
  used := used
  degree := degree
  small i s := (e.bounded i s).small.trans (small h R).2
  smooth n := ⟨max ((rates Q.d t R).high n) (Gauge.reverseCost ι (rates Q.d t R) n),
    fun i s => ⟨((e.bounded i s).high n).trans (le_max_left _ _),
      ((e.bounded i s).inverse (small h R).1 n).trans (le_max_right _ _)⟩⟩
  commutes i s := (e.bounded i s).symmetry
  finite i := last_valid (e i).choose_spec.2.2
  variation := e.extension h

theorem realize (P : Packet τ L t R m a I) (u : ∀ i, (P.run i).Key)
    (k : I → Manual.Symbol ι) (h : Ready Q.d t)
    (used : ∀ i, (u i,k i)∈((P.run i).events (P.key i)).support)
    (degree : ∀ i, (Manual.letters ι).degree (k i)=r) :
    ∃ g, Presents P u k r g ∧ Fourier.Vertical.Offer P u k r g := by
  obtain ⟨g,e⟩ := present P u k h used degree
  exact ⟨g,e,e.offer h used degree⟩

end HaefligerThurston.Paths.Offer
