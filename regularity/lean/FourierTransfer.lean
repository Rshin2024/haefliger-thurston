import FourierStart
/-!
# Signed spatial transfer directly from lists of raw lifts

A single set of raw maps can be used throughout the input chain.
Only entries appearing in the same input simplex need to be close.
The formal row and filling hypotheses remain explicit.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Start
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Pool Wall.Tuples.Cluster
open HaefligerThurston.Refinement.Tuples

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    (S : Set (Lifts ι)) {h : I → ℕ} {k j m r p l M q : ℕ}
    {B : Labels h p} {Y : Matrix (shape (F ι H n)) h} {u : Y.Filler}

def Input (B : Labels h p) (k l : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (i : I) (w : List (Lifts ι)), B.ok (k+1) i ∧ w.length ≤ 2^(k+1)+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, g ∈ S) ∧
    (∀ f ∈ w, ∀ g ∈ w, Near (s.t^(n+2)*s.R) (action f) (action g)) ∧
    z = Finsupp.single i (simplex (w.map π.ρ))

lemma raw (a : ∀ f ∈ S, Initial s q f) : Upgrade.Raw (prepare s) π (π.ρ '' S) q := by
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f,rfl,(a f hf).raw⟩

lemma input_raw (a : ∀ f ∈ S, Initial s q f) (e : (prepare s).Live 0)
    {z : I →₀ Normal G} (w : Input s π S B k l z) :
    (prepare s).RawItem π (π.ρ '' S) B (k+1) l z := by
  obtain ⟨g,i,w,hi,hl,hp,hw,h,rfl⟩ := w
  have he := (enter π e {y | y ∈ w} (fun f hf => a f (hw f hf)) h).1
  refine ⟨g,i,w.map π.ρ,hi,by simpa,by simpa,?_,?_,rfl⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact ⟨x,hw x hx,rfl⟩
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact (prepare s).actual_mono π (by omega) (he _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩)

theorem transfer_from_lifts [Nonempty ι]
    (d : ((prepare s).formal.pool (poly M)).rows B Y.row r)
    (f : ((prepare s).formal.pool (poly M)).fast B Y u j)
    (e : l < p) {z : I →₀ Normal G} (g : Terms (Input s π S B k l) m z)
    (a : ∀ f ∈ S, Initial s q f)
    (clock : s.t*s.R^(power ι n * precisionCost ι n q (k+1) r j p) ≤ 1) :
    Terms ((prepare s).Spatial π (π.ρ '' S) B (k+1+rowCost r p+3) (l-1) q)
      (m * allowance M (k+1+rowCost r p+3)) ((transfer (π.evaluate s.t) Y).d z) ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) B (k+1+fillCost r j p) (l+1) q)
      (m * allowance M (k+1+fillCost r j p))
      ((transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u).value l z) := by
  rw [pow_mul] at clock
  have hc : (prepare s).t * (prepare s).R^precisionCost ι n q (k+1) r j p ≤ 1 := clock
  have h₁ := Upgrade.relax (s:=prepare s) (le_max_left _ _) (show
    (prepare s).t*(prepare s).R^max (Upgrade.power ι n (k+1+rowCost r p+3) q)
      (Upgrade.power ι n (k+1+fillCost r j p) q) ≤ 1 from hc)
  have hh := (prepare s).live_mono (Nat.zero_le _) (Upgrade.affordable h₁)
  exact (prepare s).spatial_transfer π (π.ρ '' S) d f e
    (g.relax (fun _ => input_raw s π S a hh)) (raw s π S a) hc

end HaefligerThurston.Fourier.Start
