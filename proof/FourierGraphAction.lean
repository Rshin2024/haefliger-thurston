import FourierGraphCollar
/-!
# Uniform bounds for the actor on any normalized color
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

variable [DecidableEq ι] {w : Point n→Lifts ι} {R : Gauge.Rates} {L : Set (Space ι)}

def combined (R : Gauge.Rates) (B : ℕ→ℝ) (m r : ℕ) :=
  Gauge.joinCost r (R.high (r+1)) (R.joint m (r+1)+B (r+1))

lemma combined_nn (R : Gauge.Rates) (h : ∀ r, 0≤B r) (m r : ℕ) :
    0≤combined R B m r :=
  (add_nonneg (R.ja _ _) (h _)).trans (Gauge.join_ge (R.ha _) (add_nonneg (R.ja _ _) (h _)) _)

def actionCost (ι : Type) [Fintype ι] (R : Gauge.Rates) (B : ℕ→ℝ) (n r : ℕ) :=
  Gauge.price r (combined R B n r) (Gauge.reverseCost ι R (r+1)+1)

lemma moving (v : Gauge.Varies d (R.joint n) w (w (corner 0)))
    (h : Controlled d B g) (hb : ∀ r, 0≤B r)
    (a : Gauge.Actor L R (w (corner 0))) (e : R.small≤1/8) (hd : 0≤d) (hu : d≤1) :
    Controlled d (actionCost ι R B n) (fun t => w t * g t * (w (corner 0))⁻¹) := by
  let K := fun r => R.joint n r+B r
  let A : Gauge.Rates := { R with joint := combined R B, ja := combined_nn R hb }
  have x : Gauge.Varies d K w (w (corner 0)) :=
    v.mono hd (fun _ => le_add_of_nonneg_right (hb _))
  have y : Gauge.Varies d B g 1 := by
    unfold Gauge.Varies;rw [action_one];exact h
  have u := x.mul (y.mono (B:=K) hd (fun _ => le_add_of_nonneg_left (R.ja n _))) hu
    (fun r => add_nonneg (R.ja n r) (hb r)) a.high (Gauge.Actor.one L R).high
  rw [mul_one] at u
  have v' : Gauge.Varies d (A.joint n) (fun t => w t*g t) (w (corner 0)) := u
  have a' : Gauge.Actor L A (w (corner 0)) := ⟨a.small,a.high,a.symmetry⟩
  exact v'.normalized a' e

theorem act_color {F : Gauge.Plots ι X} {u : Fin (n+1)→X}
    (e : Gauge.Realizes F u L R d w) {a : Point n→Actual ι}
    (proj : ∀ t, (torus ι).ρ (w t) = a t)
    (h : Smooth d B (normalizeAt p)) (hb : ∀ r, 0≤B r)
    (hd : 0≤d) (hu : d≤1) :
    Smooth d (actionCost ι R B n) (normalizeAt (fun t => a t * p t)) := by
  obtain ⟨g,hg,v⟩ := h
  let R' : Gauge.Rates := { R with small := 1/8, nn := by norm_num }
  have a' : Gauge.Actor L R' (w (corner 0)) :=
    ⟨e.small _,e.forward _,(e.commutes _).1⟩
  refine ⟨_,?_,moving (R:=R') e.variation v hb a' le_rfl hd hu⟩
  intro t
  simp only [map_mul,map_inv,proj,hg,normalizeAt,mul_inv_rev,mul_assoc]

end HaefligerThurston.Fourier.Graph
