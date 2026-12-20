import FourierSlotExistence
/-!
# One discard makes all seam identities valid on every finite label
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit

open ThinArray.Internal.Comparison (Trivial)
variable [DecidableEq ι] {I : Type} {u : Direction I R} {β : ThinArray.Weight I}
   {W : ThinArray.Witness β}

variable {σ : Localize.Label ι N}
    {F G : I→FiniteSlot.Plot (Space ι) n}
    {X Y : (Model σ β).Plot n}



lemma tiny (p : represent X F) (he : 0<ε) :
    ∀ᶠ i in cofinite, ∀ t z, ‖observation σ ((F i).val t) z-z‖≤ε := by
  obtain ⟨w,f,h,U,u,a⟩ := SmoothFamily.represents (p:=fun t => (X.val t).val) X.good
  filter_upwards [Represents.uniform p h,a,u.small 1 he] with i e b k
  intro t z
  have v := (k (t.val,z)).value
  rw [b] at v
  exact (congrArg norm (congrArg (·-z) (congrFun (e t) z))).le.trans v

omit [DecidableEq ι] in
lemma continuous (σ : Localize.Label ι N) : Continuous (frame σ) :=
  (split _).continuous.add continuous_const

omit [DecidableEq ι] in
lemma continuous_rev (σ : Localize.Label ι N) : Continuous (frame σ).symm :=
  (split _).symm.continuous.comp (continuous_id.sub continuous_const)

omit [DecidableEq ι] in
lemma value_at (σ : Localize.Label ι N) (g : Equiv.Perm (Space ι)) (z : Space ι) :
    observation σ g (frame σ z)=frame σ (g z) := by
  change frame σ (g ((frame σ).symm (frame σ z))) = _
  rw [Equiv.symm_apply_apply]

omit [DecidableEq ι] in
lemma align {x y : Space ι} {f : FiniteSlot.Plot (Space ι) n}
    (e : 0<ε)
    (p : ∀ t z, ‖observation σ (f.val t) z-z‖≤ε/2)
    (h : ∀ t z, dist z (frame σ x)<ε →
      observation σ (f.val t) (z+split (Base σ) (y-x))=
        observation σ (f.val t) z+split (Base σ) (y-x)) :
    FiniteSlot.Align f.val f.val x y := by
  intro t
  refine ⟨(Equiv.addRight (y-x)).symm,?_⟩
  have c : Continuous (fun z : Point n × Space ι => frame σ (x+z.2)) :=
    (continuous σ).comp (continuous_const.add continuous_snd)
  have b : ∀ᶠ q : Point n × Space ι in 𝓝 (t,0), dist (frame σ (x+q.2)) (frame σ x)<ε/2 :=
    by
      have h₀ := (c.continuousAt (x:=(t,(0:Space ι)))).tendsto
      simp only [add_zero] at h₀
      exact h₀ (Metric.ball_mem_nhds _ (_root_.half_pos e))
  filter_upwards [b] with q v
  let z := (f.val q.1).symm (x+q.2)
  have dz : f.val q.1 z=x+q.2 := Equiv.apply_symm_apply ..
  have a := p q.1 (frame σ z)
  rw [value_at,dz,←dist_eq_norm,dist_comm] at a
  have w := h q.1 (frame σ z) (by linarith [dist_triangle (frame σ z) (frame σ (x+q.2)) (frame σ x)])
  change observation σ (f.val q.1) (frame σ z + split (Base σ) (y-x))=_ at w
  have j (s) : frame σ s+split (Base σ) (y-x)=frame σ (s+(y-x)) := (result _ _ _ _).symm
  rw [j,value_at,value_at,dz,j,show x+q.2+(y-x)=y+q.2 by abel] at w
  have r : (f.val q.1).symm (y+q.2)=z+(y-x) :=
    (f.val q.1).symm_apply_eq.mpr ((frame σ).injective w).symm
  rw [r]
  exact ((Equiv.addRight (y-x)).symm_apply_apply z).symm

theorem admissible (p : represent X F) :
    ∀ᶠ i in cofinite, (FiniteSlot.periodic (line σ)).fits (F i) := by
  obtain ⟨δ,hδ,b⟩ := Represents.paired (p:=fun t => (X.val t).val) p
    (C:=tests I σ) (fun t => (X.val t).property)
  filter_upwards [tiny p (_root_.half_pos hδ),b] with i e w
  intro x y u
  exact align hδ e (fun t z hz => w t _ _ (match_step i u) z hz)

theorem exists_rep [Nonempty ι] (X : (Model σ β).Plot n) :
    ∃ F, represent X F ∧ ∀ i, (FiniteSlot.periodic (line σ)).fits (F i) := by
  obtain ⟨F,h⟩ := representative X
  let T := FiniteSlot.periodic (line σ)
  let G := fun i => if T.fits (F i) then F i else FiniteSlot.Plot.base
  have e : F =ᶠ[cofinite] G := (admissible h).mono fun _ a => (ite_eq_left a).symm
  refine ⟨_,eventual h e,fun i => ?_⟩
  unfold G
  split
  · assumption
  exact T.base _

end Boxes

end HaefligerThurston.Fourier.Slot
