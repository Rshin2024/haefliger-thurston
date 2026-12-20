import FourierGaugePath
/-!
# An actual control for the literal torus style in the diagram algebra
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower.Mix
variable [Nonempty ι] {F : Plots ι X} {H : Plots ι Y}

omit [Nonempty ι] in
lemma join_value {v : Fin (m+1)→X×Y} {g h : Point m→Lifts ι}
    (x : Tracks F (Prod.fst ∘ v) g) (y : Tracks H (Prod.snd ∘ v) h) :
    Tracks (F.join H) v (fun t => g t*h t) := by
  intro t z
  change F.value (Diagram.Bary.ofWeights (Prod.fst ∘ v) t)
    (H.value (Diagram.Bary.ofWeights (Prod.snd ∘ v) t) (project z)) = _
  rw [y,x]
  rfl

omit [Nonempty ι] in
theorem Admits.join (x : Admits γ k F) (y : Admits γ k H) (e : k+1≤γ.cutoff) :
    Admits γ (k+1) (F.join H) := by
  let R := γ.rates k
  have hs : R.grow.small ≤ 1/8 := γ.live e
  constructor
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact (x.visible u.1 v.1).mul (y.visible u.2 v.2) hs γ.nonneg
  intro m v a
  obtain ⟨g,q,hg,ag⟩ := x.blends (Prod.fst ∘ v) a.1
  obtain ⟨h,t,hh,ah⟩ := y.blends (Prod.snd ∘ v) a.2
  refine ⟨_,join_value q t,fun t => (hg t).mul (hh t) (R.up.low.trans hs),?_⟩
  have u := x.visible a.1 a.1
  have w := y.visible a.2 a.2
  have f := ag.mul ah γ.unit (R.ja m) u.left.high w.left.high
  change Varies γ.scale (R.grow.joint m) _ (pick (F.vertex a.1*H.vertex a.2))
  rw [pick_mul u w hs]
  exact f.mono γ.nonneg (fun _ => (le_max_right _ _).trans (le_max_left _ _))

namespace Setup
def control (γ : Setup ι) : Diagram.Control (Diagram.Torus.style ι) γ.cluster where
  ok k {_} F := k≤γ.cutoff → Admits γ k F
  weak e u h := (u (e.trans h)).weak e
  unit k _ := Gauge.unit γ k
  section_ok {k X} f {U} hg h e := by
    have he : Set.range f ⊆ U := by rintro _ ⟨x,rfl⟩;exact h x
    exact of_vertices (γ:=γ) (k:=k) (Setup.subset (hg (Nat.le_of_succ_le e)) he)
      (Nat.le_of_succ_le e)
  path h e := (h (Nat.le_of_succ_le e)).path (Nat.le_of_succ_le e)
  project {k X F} h := ⟨Set.range F.vertex,fun e =>
    ((h (Nat.le_of_succ_le e)).weak (Nat.le_succ k)).faces,fun x => ⟨x,rfl⟩⟩
  join x y e := (x (Nat.le_of_succ_le e)).join (y (Nat.le_of_succ_le e)) e

lemma actual (e : k≤γ.cutoff) (h : γ.control.ok k F) : Admits γ k F := h e

end Setup

end HaefligerThurston.Fourier.Gauge
