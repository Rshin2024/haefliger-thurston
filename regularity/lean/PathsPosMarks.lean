import PathsPosDetect
import FourierGraphColorBase

/-!
# Position splittings on genuine torus pair labels

A nonzero normalized orbit fixes every relative motion. Therefore
one reference per common germ gives an integral splitting costing
at most two signed symbols. This also works for simultaneous colors
with the same common exterior and arbitrary pairwise test region.
-/

noncomputable section
namespace HaefligerThurston.Paths.Pos.Marks
open Refinement Refinement.Tuples Fourier Fourier.Graph AffinePlot.Sheets
open scoped Classical Diagram

variable {ι κ : Type} [Fintype ι] {n : ℕ}

lemma same_move {X : Type} (S : Set (Ω ι)) (p : X → Actual ι) (g : Actual ι) :
    Same S p (fun t => p t*g) := by
  simpa using (Same.refl S p).right 1 g

abbrev Plain (ι : Type) [Fintype ι] (n : ℕ) (d : ℝ) (A : ℕ → ℝ) :=
  {F : Model ι (Fin (n+1)) // Smooth d A (normalizeAt (sample F id))}

def pair (S : Set (Ω ι)) (n : ℕ) (d : ℝ) (A : ℕ → ℝ) :
    Difference (Graph.Chains ι) (Plain ι n d A) where
  val F := fromModel (Graph.act ι) F.val
  basis := orbitBasis _
  basic F := basis_mark _ (d:=n) ⟨_,⟨_,_,_,List.length_ofFn,rfl⟩,rfl⟩
  rel F H := Same S (sample F.val id) (sample H.val id)
  equiv := ⟨fun _ => Same.refl _ _,fun a => Same.symm a,fun a b => Same.trans a b⟩
  collision := by
    intro F H e h
    obtain ⟨g,u⟩ := model_rigid (Graph.injective ι) e h
    rw [u]
    exact same_move S (sample F.val id) g

lemma pair_atom (S : Set (Ω ι)) (n : ℕ) (d : ℝ) (A : ℕ → ℝ) (z : Graph.Chains ι) :
    (pair S n d A).atom z ↔ Graph.Marked S d A n z := by
  constructor
  · rintro ⟨F,H,g,rfl⟩
    exact ⟨F.val,H.val,⟨F.property,H.property,g⟩,rfl⟩
  rintro ⟨F,H,g,rfl⟩
  exact ⟨⟨F,g.left⟩,⟨H,g.right⟩,g.same,rfl⟩

theorem marked (S : Set (Ω ι)) (n : ℕ) (d : ℝ) (A : ℕ → ℝ) :
    Splits (Graph.Marked S d A n) (Graph.Marked S d A n) 2 :=
  (pair S n d A).split.change (fun _ => (pair_atom ..).mpr) (fun _ => (pair_atom ..).mp) le_rfl

abbrev Palette (ι κ : Type) [Fintype ι] (n : ℕ) (E : Set (Ω ι)) (d : ℝ) (A : ℕ → ℝ) :=
  {F : Color.Palette ι κ (Fin (n+1)) // Color.Good E d A F}

lemma color_faithful (ι κ : Type) [Fintype ι] : Function.Injective (Color.base ι κ) := by
  intro x y e
  funext i
  exact Graph.injective ι (congrFun e i)

def colored (κ : Type) (S V : Set (Ω ι)) (n : ℕ) (d : ℝ) (A : ℕ → ℝ) :
    Difference (Color.Cycle ι κ) (Palette ι κ n S d A) where
  val F := Color.realize F.val
  basis := orbitBasis _
  basic F := basis_mark _ (d:=n) ⟨_,⟨_,_,_,List.length_ofFn,rfl⟩,rfl⟩
  rel F H := ∀ i, Same V (Color.plots F.val i) (Color.plots H.val i)
  equiv := ⟨fun _ _ => Same.refl _ _,fun h i => (h i).symm,fun h g i => (h i).trans (g i)⟩
  collision := by
    intro F H e h i
    obtain ⟨g,u⟩ := model_rigid (color_faithful ι κ) (F:=F.val) (U:=H.val) e h
    rw [u]
    exact same_move V (Color.plots F.val i) (g i)

lemma colored_atom (S V : Set (Ω ι)) (n : ℕ) (d : ℝ) (A : ℕ → ℝ) (z : Color.Cycle ι κ) :
    (colored κ S V n d A).atom z ↔ Color.Marked S V d A n z := by
  constructor
  · rintro ⟨F,H,g,rfl⟩
    exact ⟨F.val,H.val,⟨F.property,H.property,g⟩,rfl⟩
  rintro ⟨F,H,g,rfl⟩
  exact ⟨⟨F,g.left⟩,⟨H,g.right⟩,g.close,rfl⟩

theorem simultaneous (κ : Type) (S V : Set (Ω ι)) (n : ℕ) (d : ℝ) (A : ℕ → ℝ) :
    Splits (Color.Marked (κ:=κ) S V d A n) (Color.Marked S V d A n) 2 :=
  (colored κ S V n d A).split.change (fun _ => (colored_atom ..).mpr)
    (fun _ => (colored_atom ..).mp) le_rfl

end HaefligerThurston.Paths.Pos.Marks
