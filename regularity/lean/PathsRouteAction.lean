import PathsRouteLetters

/-!
# Marked action of a selected actor word

Shuffle once, pull the operand to the resulting parameter simplex,
and apply each original actor there. This uses one unit of the gate
budget per original leg, regardless of the number of shuffle terms.
-/

noncomputable section
namespace HaefligerThurston.Paths.Manual
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Localize
open Sheets
open scoped Diagram Classical

variable {ι I κ X Y : Type} [Fintype ι] {p t n m k r : ℕ}
  {B : Manual ι I p} {D : Localize.Gate ι p t} {i j l : I}
  {a b : Gauge.Tag ι} {Z : Color.Cycle ι κ}

def aligned (F : Model ι X) (U : Color.Palette ι κ X) :=
  (Color.join F U).pull (fun x => (x,x))

lemma aligned_one (U : Color.Palette ι κ X) : aligned (one ι X) U = U := by
  apply Diagram.Family.ext
  · funext x i;exact one_mul _
  · funext v i;exact one_mul _

lemma aligned_mul (F G : Model ι X) (U : Color.Palette ι κ X) :
    aligned (follow F G) U = aligned G (aligned F U) := by
  apply Diagram.Family.ext
  · funext x i;exact mul_assoc _ _ _
  · funext v i;exact mul_assoc _ _ _

def prepared (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ) (i : I)
    (U : Color.Palette ι κ (Fin (n+1))) :=
  Color.Good (protect (B.label i).walls (tolerance p t) k) (D.bound (B.stage i) k) (D.high k) U

lemma prepared.relax {U : Color.Palette ι κ (Fin (n+1))}
    (e : B.prepared D k i U) (u : k≤r) : B.prepared D r i U :=
  Color.Good.weaken e (protect_mono (tolerance_pos ..).le Set.Subset.rfl u) (D.pos _)
    (D.wider u (Nat.add_le_add_left u _)) (envelope_mono u) (Localize.positive ι D.rates p _)

lemma prepared.pull {U : Color.Palette ι κ (Fin (n+1))}
    (e : B.prepared D k i U) (v : Fin (m+1) → Fin (n+1)) (a : k<t) (b : m≤p+2) :
    B.prepared D (k+1) i (U.pull v) :=
  (Color.Good.pull (Color.enough (D.ok _ a.le)) v e).weaken
    (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (Localize.faces b) (Localize.positive _ _ _ _)

variable [DecidableEq ι]

lemma Leg.apply {F : Model ι (Fin (n+1))} {U : Color.Palette ι κ (Fin (n+1))}
    (e : B.Leg D i j F) (u : B.prepared D k i U) (a : k<t) (b : n≤p+2) :
    B.prepared D (k+1) j (aligned F U) := by
  have g : Color.Actor (B.label i).symmetry D.rates (D.bound (B.stage i) k)
      (tolerance p t) F := by
    constructor
    intro m v
    obtain ⟨f,h,w⟩ := e.uses m v
    exact ⟨_,Localize.enlarge h (D.anti (Nat.sub_le _ _)),w⟩
  have t' := Color.Good.join (Color.enough (D.ok _ a.le))
    (Color.allows (spend (k:=k) e.edge.included)) g u (fun x : Fin (n+1) => (x,x))
  exact t'.weaken Set.Subset.rfl (D.pos _) (D.wider (Nat.le_succ _)
    (by have := e.near.2;omega)) (Localize.acts b) (Localize.positive _ _ _ _)

lemma Route.apply {F : Model ι (Fin (n+1))} {U : Color.Palette ι κ (Fin (n+1))}
    (e : B.Route D i j F) (u : B.prepared D k i U) (a : k+(B.height i-B.height j)≤t)
    (b : n≤p+2) :
    B.prepared D (k+(B.height i-B.height j)) j (aligned F U) := by
  induction e generalizing k U with
  | unit i => rw [aligned_one,Nat.sub_self,add_zero];exact u
  | next w h ih =>
    have g := w.drop
    have v := h.le
    rw [aligned_mul]
    exact (ih (w.apply u (by omega) b) (by omega)).relax (by omega)

lemma Word.act (e : B.Word D i j m a)
    (u : Color.Saved D k (B.stage i) (B.label i).walls n Z)
    (w : k+1+p ≤ r) (s : r≤t) (b : m+n≤p+2) :
    Terms (Color.Saved D r (B.stage j) (B.label j).walls (m+n)) (2^(m+n))
      ((Diagram.diagonal (Graph.act ι) κ).left.act a Z) := by
  obtain ⟨F,f,rfl⟩ := e
  obtain ⟨U,g,rfl⟩ := u
  rw [Color.pushed]
  apply (Color.shuffles _ _).change
  rintro _ ⟨ys,h,_,rfl⟩
  obtain ⟨v,rfl⟩ := Gauge.list_of_length h
  have x := prepared.pull (B:=B) (D:=D) (i:=i) (k:=k) g (Prod.snd ∘ v) (by omega) b
  have y := f.pull (Prod.fst ∘ v)
  have t' := (y.apply x (by have := f.charge;omega) b).relax (show _ ≤ r by
    have := f.charge;omega)
  refine ⟨_,t',?_⟩
  exact (Color.realize_pull (F:=Color.join F U) v).symm

end HaefligerThurston.Paths.Manual
