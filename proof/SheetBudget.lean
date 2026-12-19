import SheetSeparate
import ChainScreen

/-! The color homotopy at one fixed analytic level. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}


abbrev Eligible (D : Gate ι p t) (k j : ℕ) (V : Markers ι p) :=
  Saved D k j V (κ:=Set ι)

def split (D : Gate ι p t) (k j : ℕ) (V : Markers ι p) (i : ι) :=
  separate (protect V (tolerance p t) k) (D.bound j k) (D.high k) (Localize.coordinates ι) i

lemma sums (D : Gate ι p t) (k j : ℕ) (V : Markers ι p)
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) :
    ∑ i, split D k j V i y = y - change (protect V (tolerance p t) k)
      (D.bound j k) (D.high k) (Localize.coordinates ι) y := by
  unfold split
  rw [separate_sum,change_empty e]

lemma splits (D : Gate ι p t) (k j : ℕ) (V : Markers ι p)
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) (v : origin ι y=0) :
    ∑ i, split D k j V i y = y := by
  rw [sums _ _ _ _ e,last_zero _ (by simp [Localize.coordinates]) e v,sub_zero]

lemma sep_new (D : Gate ι p t) (k j : ℕ) (V : Markers ι p) (i : ι) (y : Bundle ι) :
    zeroSheet i (split D k j V i y)=0 := split_zero _ _ _

lemma sep_origin (D : Gate ι p t) (k j : ℕ) (V : Markers ι p) (i : ι) (y : Bundle ι) :
    origin ι (split D k j V i y)=0 := kept_zero i (sep_new ..)

lemma tight (h : Terms (Eligible D k j V n) r y) :
    y ∈ Diagram.Grid.genuine (base ι (Set ι)) :=
  h.mem _ (fun _ a => Single.genuine a)

variable [Nonempty ι]

theorem closed (w : Terms (Eligible D k j V n) r y)
    (a : k<t) (c : n≤p+2) (e : memberOf l y) (i : ι) :
    memberOf (i::l) (split D (k+1) j V i y) := by
  have u := Color.unpack w a c
  have v := tight w
  refine ⟨sep_preserve u v _ _ (outside ι) e.1,?_⟩
  intro b h
  rcases List.mem_cons.mp h with rfl|g
  · exact sep_new ..
  exact sep_preserve u v _ _ (inside b) (e.2 _ g)

def expense (ι : Type) [Fintype ι] (p : ℕ) := Fintype.card ι * (2^(p+2)+2^(p+2))

omit [Nonempty ι] in
theorem price (w : Terms (Eligible D k j V n) r y)
    (a : k<t) (c : n≤p+2) (i : ι) :
    Terms (Eligible D (k+1) j V n) (r*expense ι p) (split D (k+1) j V i y) := by
  have u := sep_price (Color.unpack w a c) (Localize.coordinates ι) i
  apply u.enlarge
  rw [length_coordinates,expense,←Nat.mul_add,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.pow_le_pow_right (by decide) c) (Nat.pow_le_pow_right (by decide) c)))

end HaefligerThurston.Sheets
