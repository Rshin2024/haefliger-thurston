import AdjustPrices

/-! Output in the exact input format of the positioned bar construction. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} 
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}

variable {w : Q.Index → Bundle ι}
namespace Repair
variable (u : Before C J₀ k b f) (g : Repair C J₀ k a f D' w)
include u g

variable [DecidableEq ι] [Nonempty ι] (h : Change D D' k B) (paid : k+4≤t) (hp : 0<p)
include h paid hp

def result (u : Before C J₀ k b f) (g : Repair C J₀ k a f D' w)
    (h : Change D D' k B) (paid : k+4≤t) (hp : 0<p) : DiagramFilling (Sheets.W ι) p where
  Index := Q.Index
  h := Q.h
  X := Q.X
  stage := Q.stage
  np := Q.np
  keep := Q.keep
  vis := Q.vis
  root := Q.root
  bottom := Q.bottom
  first := Q.first
  value := Q.value
  pieces := corrected Q w
  fill := ⟨fun m => Cut.entry_degree _
    (fun _ _ _ h => seen_degree h.2.2) (g.all u h paid hp m),corrected_window _,corrected_boundary _⟩

def control (u : Before C J₀ k b f) (g : Repair C J₀ k a f D' w)
    (h : Change D D' k B) (paid : k+4≤t) (hp : 0<p) :
    Localize.Control D' (g.result u h paid hp) where
  label := C.label
  price := C.price
  mono := C.mono
  root := C.root
  start := C.start
  budget := C.budget
  row i v e := by
    apply (C.row i v e).relax
    rintro _ ⟨j,n,q,a,⟨b,c,d,t⟩,rfl⟩
    exact ⟨j,n,q,a,⟨b,c,d,h.acts t⟩,rfl⟩

set_option maxHeartbeats 800000 in
theorem launch :
    Paths.Launch (g.control u h paid hp) J₀ (k+4) b (cost p a C.price f) where
  root := u.root
  restrict := u.restrict
  terms := g.all u h paid hp
  marked := g.kernels_all u
  original := u.original.relax fun _ e => h.weak (r:=k+4) (Nat.le_add_right _ _) e
  initial := u.initial
  stages := ⟨1,g.positions⟩

end Repair
end HaefligerThurston.Sheets.Adjust
