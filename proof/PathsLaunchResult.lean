import PathsLaunchPrices

/-!
# End-to-end directed position lifting of the corrected sheet diagram

The source is the actual focused chain on the chosen initial object.
The target is a family of finite rows with a bounded incidence price,
an exact positional boundary at (0,0), and an exact erasure formula
on the original path complex.
-/

noncomputable section
namespace HaefligerThurston.Paths.Launch
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Sheets
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {p t k b : ℕ} {D : Localize.Gate ι p t}
  {R : DiagramFilling (Sheets.W ι) p} {C : Localize.Control D R}
  {J : R.Index → List ι} {f : ℕ → ℕ}

abbrev Site (R : DiagramFilling (Sheets.W ι) p) := Spectrum.Chart R.Index (Smooth.Space ι)
abbrev Slot (R : DiagramFilling (Sheets.W ι) p) := Key (Site R) (Manual.Symbol ι)
abbrev Slice (R : DiagramFilling (Sheets.W ι) p) := Slot R →₀ Bundle ι
abbrev Array (R : DiagramFilling (Sheets.W ι) p) := Pos.Stage.Family Pos.Address (Slice R)

def program (C : Localize.Control D R) (J : R.Index → List ι) (k : ℕ)
    (v : k+Paths.reserve p≤t) (s : Schedule) (h : p≤Fintype.card ι) : Pos.Stage (Slice R) :=
  ((book C J).guide D k v).program (frame_data C s h)

def first (C : Localize.Control D R) (s : Schedule) : Site R :=
  Alphabet.base (s.levels R.stage) (space C) R.h (p+1) R.root

def target (C : Localize.Control D R) (s : Schedule) : Slice R :=
  Paths.root (Manual.Symbol ι) (first C s) R.value

def old (C : Localize.Control D R) (s : Schedule) : ℕ → Slice R :=
  slices (source (R.stage ∘ Assembly.Frame.Vertex.owner))
    ((Manual.letters ι).liftAt (W ι) (matrix C) (s.levels R.stage) (space C)
      R.keep (p+1) R.pieces)

def baseCost (C : Localize.Control D R) (s : Schedule) (f : ℕ → ℕ) : ℕ → ℕ :=
  stageCost (s.levels R.stage) (p+1) (Manual.price ι p) (row C) (column p f)

structure Output (C : Localize.Control D R) (J : R.Index → List ι)
    (k b : ℕ) (f : ℕ → ℕ) (v : k+Paths.reserve p≤t) (s : Schedule) (h : p≤Fintype.card ι) where
  data : Array R
  cost : let S := program C J k v s h
         S.Mixed (p+1) (S.reachCost p) (S.hitCost p (b*2^p))
           (S.cost p (b*2^p) (baseCost C s f)) data
  boundary : (program C J k v s h).boundary data = Pos.Stage.seed (target C s)
  erase : Pos.Stage.erase data = old C s

theorem positioned (a : Launch C J k b f) (v : k+Paths.reserve p≤t)
    (s : Schedule) (h : p≤Fintype.card ι) :
    Nonempty (Output C J k b f v s h) := by
  obtain ⟨y,c,w,e⟩ := ((book C J).guide D k v).positioned (frame_data C s h)
    (a.prepare s v) (a.filling s) rfl R.bottom R.first (a.primary v) R.cycle
  exact ⟨y,c,w,e⟩

end HaefligerThurston.Paths.Launch
