import FourierGaugeTrace
/-!
# Right translation to a moving reference and agreement at every vertex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower.Mix
variable {F : Plots ι X} {v₀ : Fin (m+1)→X} {w : Point m→Lifts ι}

def reverseCost (ι : Type) [Fintype ι] (R : Rates) (r : ℕ) :=
  Tower.inversePrice ι r * R.high r

def normCost (ι : Type) [Fintype ι] (R : Rates) (m r : ℕ) :=
  price r (R.joint m r) (reverseCost ι R (r+1)+1)

lemma reverse_nn (ι : Type) [Fintype ι] (R : Rates) (r : ℕ) : 0≤reverseCost ι R r :=
  mul_nonneg ((by norm_num : (0:ℝ)≤2).trans (Tower.inversePrice_ge _ _)) (R.ha _)

lemma norm_nn (ι : Type) [Fintype ι] (R : Rates) (m r : ℕ) : 0≤normCost ι R m r :=
  price_nn (R.ja _ _) (add_nonneg (reverse_nn _ _ _) zero_le_one) _

lemma Actor.inverse [DecidableEq ι] (h : Actor S R g) (e : R.small ≤ 1/8) (r : ℕ) :
    torusGauge g⁻¹ r ≤ reverseCost ι R r :=
  Tower.inverse_linear (h.small.trans (e.trans (by norm_num))) (h.high _)

theorem Varies.normalized [DecidableEq ι] (h : Varies d (R.joint m) w g)
    (a : Actor S R g) (e : R.small≤1/8) :
    Extension d (normCost ι R m)
      (fun t => AffinePlot.Sheets.displacement (w t*g⁻¹)) := by
  obtain ⟨U,f,b,c⟩ := h
  let Y := vertical (offset m g⁻¹)
  have hY := vertical_smooth (offset_smooth m g⁻¹)
  refine ⟨U ∘ (Y+id),f.comp (hY.add contDiff_id),?_,?_⟩
  · intro r
    have u := shift_bound hY (vertical_size (offset_smooth m _) (offset_size m (a.inverse e (r+1))))
    have hb : 1 ≤ reverseCost ι R (r+1)+1 := le_add_of_nonneg_left (reverse_nn ι R (r+1))
    exact resize (compose f (hY.add contDiff_id) hb (b r) u) le_rfl
      (le_of_eq (by unfold normCost price;ring))
  · intro t x
    have y : offset m g⁻¹ (t.val,x) = action g⁻¹ x-x := rfl
    change U ((vertical (offset m g⁻¹)+(id : Total ι m→Total ι m)) (t.val,x)) = _
    dsimp only at c
    rw [vertical_eq y,c,Pi.sub_apply]
    have eq : action g (action g⁻¹ x) = x := by simpa using action_inv g⁻¹ x
    rw [eq];rfl

lemma vertex_weights (v : Fin (m+1)→X) (j : Fin (m+1)) :
    Diagram.Bary.ofWeights v (corner j) = Diagram.Bary.atPoint (v j) := by
  apply Diagram.Bary.ext
  funext f
  simp [Diagram.Bary.ofWeights,Diagram.Bary.atPoint,Pi.single_apply]

lemma Tracks.corner_value (h : Tracks F v₀ w) (j : Fin (m+1)) :
    (torus ι).ρ (w (corner j)) = F.vertex (v₀ j) := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨x,rfl⟩ := (project_quotient ι).surjective z
  have e := h (corner j) x
  change F.value (Diagram.Bary.ofWeights v₀ (corner j)) (project x) = _ at e
  rw [vertex_weights,F.valid] at e
  exact (descend_project (w (corner j)) x).trans e.symm

lemma smooth_action (h : Varies d B w g) :
    ∃ U : Total ι m→Space ι, ContDiff ℝ ∞ U ∧
    ∀ t : Point m, ∀ x, U (t.val,x)=action (w t) x := by
  obtain ⟨u,s,_,a⟩ := h
  let V := action g ∘ (ContinuousLinearMap.snd ℝ (Param m) (Space ι))
  have q : ContDiff ℝ ∞ V := (action_smooth _).comp (ContinuousLinearMap.snd ℝ (Param m) (Space ι)).contDiff
  exact ⟨u+V,s.add q,fun t x => by rw [Pi.add_apply,a];exact sub_add_cancel _ _⟩

end HaefligerThurston.Fourier.Gauge
