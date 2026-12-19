import FourierEdgeChart
/-!
# Cutting off one periodic displacement on a fixed physical patch
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable (ι) (hρ : 0<ρ)

def bump (ι : Type) [Fintype ι] (hρ : 0<ρ) : ContDiffBump (0:Space ι) :=
  ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩

def tax (ι : Type) [Fintype ι] (hρ : 0<ρ) (r : ℕ) :=
  (ThinArray.compact_size (bump ι hρ).contDiff (bump ι hρ).hasCompactSupport r).choose

def cut (ι : Type) [Fintype ι] (hρ : 0<ρ) (A : ℕ→ℝ) (r : ℕ) :=
  2^r*tax ι hρ r*A r

lemma cut_nn (a : NN A) : NN (cut ι hρ A) := by
  intro n
  have e : 0≤tax ι hρ n := (ThinArray.compact_size (bump ι hρ).contDiff
    (bump ι hρ).hasCompactSupport n).choose_spec.1
  have b := a n
  unfold cut;positivity

variable {ι}

def clip (hρ : 0<ρ) (p : Space ι) (g : Lifts ι) (x : Space ι) :=
  bump ι hρ x • displacement g (p+x)

lemma smooth (p : Space ι) (g : Lifts ι) : ContDiff ℝ ∞ (clip hρ p g) :=
  (bump ι hρ).contDiff.smul ((regular g).smooth.comp (contDiff_const.add contDiff_id))

lemma clip_out (p : Space ι) (g : Lifts ι) {x : Space ι} (hx : ρ≤‖x‖) : clip hρ p g x=0 := by
  have h : bump ι hρ x=0 := (bump ι hρ).zero_of_le_dist (by rw [dist_zero_right];exact hx)
  rw [clip,h,zero_smul]

lemma clip_in (p : Space ι) (g : Lifts ι) {x : Space ι} (hx : ‖x‖≤ρ/2) :
    clip hρ p g x=displacement g (p+x) := by
  have h : bump ι hρ x=1 := (bump ι hρ).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  rw [clip,h,one_smul]

lemma clip_bound (p : Space ι) (v : Bound d A g) (r : ℕ) :
    Rapid.Size (clip hρ p g) r (d*cut ι hρ A r) := by
  have hs : ContDiff ℝ ∞ (fun x => displacement g (p+x)) :=
    (regular g).smooth.comp (contDiff_const.add contDiff_id)
  have h : Rapid.Size (fun x => displacement g (p+x)) r (d*A r) := by
    intro x j hj
    rw [iteratedFDeriv_comp_add_left]
    exact ((Tame.size _ _ _).mono le_rfl (v r)) _ hj
  have hb := (ThinArray.compact_size (bump ι hρ).contDiff
    (bump ι hρ).hasCompactSupport r).choose_spec.2
  exact Gauge.resize (Gauge.scalar_size (bump ι hρ).contDiff hs hb h)
    le_rfl (le_of_eq (by unfold cut tax;ring))

variable [Nonempty ι]

lemma patch (p : Space ι) (v : Bound d A g) (h : ρ≤1/8) (e : d*cut ι hρ A 1≤1/2) :
    ∃ f : Pieces ι, (∀ x, Rapid.act f.val x=clip hρ p g x+x) ∧
      Rapid.Inside f.val.val ρ ∧ ∀ r, Rapid.gauge f.val r ≤ d*cut ι hρ A r := by
  have hp : Rapid.Size ((clip hρ p g+id)-id) 1 (1/2) := by
    rw [add_sub_cancel_right]
    exact (clip_bound hρ p v 1).mono le_rfl e
  obtain ⟨F,hF,hi⟩ := Gauge.perturb ((smooth hρ p g).add contDiff_id) hp
  change ⇑F = clip hρ p g+id at hF
  have hs : Rapid.Inside F.toEquiv ρ := by
    intro x hx
    change F x=x
    rw [hF,Pi.add_apply,clip_out _ _ _ hx.le,zero_add];rfl
  let q : Rapid.Diff (Space ι) := ⟨F.toEquiv,by
    change ContDiff ℝ ∞ (⇑F)
    rw [hF];exact (smooth hρ p g).add contDiff_id,hi,ρ,hs⟩
  have he : q∈localGroup ι := by
    intro x hx
    have h₀ : ρ ≤ ‖x‖ := h.trans (le_of_not_gt (fun e => hx (mem_ball_zero_iff.mpr e)))
    change F x=x
    rw [hF,Pi.add_apply,clip_out _ _ _ h₀,zero_add];rfl
  have spec : Rapid.act q=clip hρ p g + id := hF
  refine ⟨⟨q,he⟩,fun x => congrFun spec x,hs,fun r => ?_⟩
  apply Rapid.gauge_le
  change Rapid.Size (Rapid.act q-id) _ _
  rw [spec,add_sub_cancel_right]
  exact clip_bound _ _ v _


end HaefligerThurston.Fourier.Edge
