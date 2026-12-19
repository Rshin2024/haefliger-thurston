import FourierVerticalRefine
/-!
# Finite chart signatures, exact packet readings and monotone collar levels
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

/-- The discrete data to hold constant in a simultaneous array. -/
@[ext] structure Pattern (ι : Type) (D : ℕ) where
  reserved : Finset ι
  walls : Localize.Markers ι D
  first : ι → Graph.Cuts D
  flags : Set ι
  height : Fin (D+2)
  cuts : ∀ j, (j,first j)∈walls
  pinned : ∀ j∈flags, j∈reserved

variable {D : ℕ}

namespace Pattern
omit [DecidableEq ι] [Nonempty ι] in
instance finite : Finite (Pattern ι D) := by
  apply Finite.of_injective
    (fun x : Pattern ι D => (x.reserved,x.walls,x.first,x.flags,x.height))
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Pattern.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

def tag (p : Pattern ι D) : Localize.Label ι D where
  active := True
  reserved := p.reserved
  walls := p.walls
  first := p.first
  axes := ∅

def level (p : Pattern ι D) := D+1-p.height.val

def drawn (p : Pattern ι D) := retag p.tag p.level

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma covers (p : Pattern ι D) : p.tag.Protected Set.univ := fun j _ => p.cuts j

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma first_eq (p : Pattern ι D) : Graph.Color.first p.drawn=Graph.Color.first p.tag :=
  retag_first _ _

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma gap_le (p : Pattern ι D) : Slot.Boxes.width (finer D p.level) ≤ Slot.Boxes.width D := by
  rw [width_finer]
  exact div_le_self (width_pos D).le (le_add_of_nonneg_left (by positivity))

end Pattern

def scheme (P : Paths.Packet τ L t R l b' I)
    (u : ∀ i, (P.run i).Key) (h : ∀ i, (P.run i).Eligible (u i)) (i : I) :
    Pattern ι Q.d where
  reserved := ((P.run i).label (u i)).reserved
  walls := ((P.run i).label (u i)).walls
  first := ((P.run i).label (u i)).first
  flags := {j | j∈(P.run i).flags (u i)}
  height := ⟨_,Nat.lt_succ_of_le (h i).bound⟩
  cuts j := (P.run i).label_cuts _ j trivial
  pinned _ := (P.run i).label_flags _ _

def blueprint (P : Paths.Packet τ L t R l b' I) := scheme P P.key P.certified

structure Screen (P : Paths.Packet τ L t R l b' I) (u : ∀ i, (P.run i).Key) where
  name : Pattern ι Q.d
  eligible : ∀ i, (P.run i).Eligible (u i)
  common : ∀ i, scheme P u eligible i=name

namespace Screen
variable (H : Screen P u)

def stage : Stage ι I where
  N := finer Q.d H.name.level
  tag := H.name.drawn
  covers := retag_covers H.name.covers _
  flags := H.name.flags
  selected := fun _ => H.name.pinned _
  axes i := (P.run i).subspace (u i)
  free i := (H.eligible i).nonzero
  passive i _ h j e := by
    apply ((P.run i).label _).coordinate ((H.eligible i).permitted h)
    change j∈H.name.reserved at e
    rw [←H.common i] at e
    exact e
  index := Classical.choice inferInstance

lemma anchor (i : I) : H.stage.anchor=Graph.Color.first ((P.run i).label (u i)) := by
  change Graph.Color.first H.name.drawn=_
  rw [H.name.first_eq,←H.common i];rfl

lemma reserve (i : I) : H.stage.reserved=(((P.run i).label (u i)).reserved:Set ι) := by
  change (H.name.reserved:Set ι)=_
  rw [←H.common i];rfl

lemma selected (i : I) : H.stage.flags={j | j∈(P.run i).flags (u i)} := by
  change H.name.flags=_
  rw [←H.common i];rfl

lemma walls (i : I) : H.name.walls=((P.run i).label (u i)).walls := by rw [←H.common i];rfl
lemma height (i : I) : H.name.height.val=(P.run i).height (u i) := by rw [←H.common i];rfl

end Screen

end HaefligerThurston.Fourier.Vertical
