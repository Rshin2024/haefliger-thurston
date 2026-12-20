import FourierGaugeSection
/-!
# Uniform variation of the straight homotopy from the section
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
lemma path_value {v : Fin (m+1)→Bool×X} {g h z : Point m → Lifts ι}
    (q : Tracks (sectionOf F.vertex) (Prod.snd ∘ v) g)
    (r : Tracks F (Prod.snd ∘ v) h)
    (e : ∀ t, action (z t)=linear (fun i => (if (v i).1 then h else g) t) t)
    (a : ∀ t x, ‖action (g t) x-action (h t) x‖<1/2) :
    Tracks ((Diagram.Torus.style ι).path F) v z := by
  intro t x
  change (Diagram.Torus.mean ι).blend (Diagram.Bary.ofWeights (Prod.fst ∘ v) t)
    ((sectionOf F.vertex).value (Diagram.Bary.ofWeights (Prod.snd ∘ v) t) (project x))
    (F.value (Diagram.Bary.ofWeights (Prod.snd ∘ v) t) (project x)) = _
  rw [q,r,e,linear,mix_apply]
  apply (Diagram.Torus.two_point _ _ (a t x) (Prod.fst ∘ v) t).trans
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply];split <;> rfl

theorem Admits.path (q : Admits γ k F) (e : k≤γ.cutoff) :
    Admits γ (k+1) ((Diagram.Torus.style ι).path F) := by
  let R := γ.rates k
  constructor
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (q.visible x.2 y.2).up R.up γ.nonneg
  intro m v a
  obtain ⟨g,g₀,g₁,g₂⟩ := affine q.faces e (Prod.snd ∘ v) a.2
  obtain ⟨h,h₀,h₁,h₂⟩ := q.blends (Prod.snd ∘ v) a.2
  let w := fun i => if (v i).1 then h else g
  have hw (i t) : Actor γ.sym R (w i t) := by
    unfold w;split
    · exact h₁ t
    · exact g₁ t
  let D := fun r => R.joint m r + R.sectionCost m r
  have hd (i) : Varies γ.scale D (w i) (pick (F.vertex a.2)) := by
    unfold w;split
    · exact h₂.mono γ.nonneg (fun r => le_add_of_nonneg_right
        (affine_nn (R.pa r) m r))
    · exact g₂.mono γ.nonneg (fun r => le_add_of_nonneg_left (R.ja _ r))
  choose z hz using fun t : Point m => blend t (v:=fun i => w i t) (fun i =>
    (hw i t).small.trans ((γ.live e).trans (by norm_num)))
  exact ⟨z,path_value g₀ h₀ hz (fun t => (g₁ t).near (h₁ t) (γ.live e)),
    fun t => (Actor.mix (fun i => hw i t) t (hz t)).up R.up,
    (Varies.blend hd hz).mono γ.nonneg
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))⟩

end HaefligerThurston.Fourier.Gauge
