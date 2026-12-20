import FourierGraphTree
import GridInclusion
/-!
# Passing the controlled torus families through the actual group inclusion
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open Diagram.Bary Diagram.Grid
open scoped Classical
variable {a : List (Knob ι)} {v : Fin (m+1) → Positions ι n}

abbrev Model (ι : Type) [Fintype ι] (X : Type) := Diagram.Family (model (Actual ι)) X
abbrev act (ι : Type) [Fintype ι] := Diagram.Torus.actionOf ι

def sample (F : Model ι X) (v : Fin (n+1)→X) :=
  fun t : Point n => F.value (ofWeights v t)

lemma injective (ι : Type) [Fintype ι] : Function.Injective (act ι) :=
  fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))

lemma coords_corner (j : Fin (n+1)) :
    coordinates (atPoint j) = corner j := by
  apply Subtype.ext
  funext i
  change (if j=i then (1:ℝ) else 0)=(Pi.single j 1 : Fin (n+1)→ℝ) i
  by_cases h : j=i
  · subst i;simp
  · simp [h,Ne.symm h]

lemma tracks_value {F : Gauge.Plots ι X} {v : Fin (n+1)→X}
    (e : Gauge.Tracks F v g) (t : Point n) :
    act ι ((torus ι).ρ (g t)) = F.value (ofWeights v t) := by
  funext z
  obtain ⟨x,rfl⟩ := (project_quotient ι).surjective z
  exact (descend_project (g t) x).trans (e t x).symm

theorem render {F : Gauge.Plots ι X} {v : Fin (n+1)→X} {R : Gauge.Rates} {S : Set (Space ι)}
    (e : Gauge.Realizes F v S R d g) :
    ∃ H : Model ι (Fin (n+1)), (inclusion (act ι)).send H = F.pull v ∧
      Smooth d (Gauge.normCost ι R n) (normalizeAt (sample H id)) := by
  let H : Model ι (Fin (n+1)) :=
    { vertex := fun j => (torus ι).ρ (g (corner j))
      value := fun b => (torus ι).ρ (g (coordinates b))
      valid := fun j => by rw [coords_corner];rfl }
  have he : (inclusion (act ι)).send H = F.pull v := by
    apply Diagram.Family.ext
    · funext i
      exact e.tracks.corner_value i
    · funext b
      change act ι ((torus ι).ρ (g (coordinates b))) = F.value (b.map v)
      rw [tracks_value e.tracks]
      exact congrArg (fun q => F.value (Diagram.Bary.map v q)) (restore b)
  have hp : ∀ t, (torus ι).ρ (g t) = sample H id t := by
    intro t
    apply injective
    rw [tracks_value e.tracks]
    exact (congrArg (fun W : Gauge.Plots ι (Fin (n+1)) => W.value (ofWeights id t)) he).symm
  exact ⟨H,he,normalize g,normalize_projects hp,e.normalized⟩

theorem descend_model {F : Gauge.Plots ι X} {v : Fin (n+1)→X} {R : Gauge.Rates}
    {S : Set (Space ι)} (e : Gauge.Realizes F v S R d g)
    {H : Model ι X} (hv : (inclusion (act ι)).send H = F) :
    Smooth d (Gauge.normCost ι R n) (normalizeAt (sample H v)) := by
  have p : ∀ t, (torus ι).ρ (g t) = sample H v t := by
    intro t
    apply injective
    rw [tracks_value e.tracks,←hv];rfl
  exact ⟨normalize g,normalize_projects p,e.normalized⟩

end HaefligerThurston.Fourier.Graph
