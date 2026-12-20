import FourierVerticalMask
/-!
# Smooth interpolation of arbitrary displacements on a single physical cut
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι}

open Graph
abbrev Joint (ι : Type) [Fintype ι] (n : ℕ) := Param n × Space ι → Space ι
variable {U : Joint ι n}

def step (U : Joint ι n) (g : Space ι→ℝ) (j : ι) (l : ℤ) (p : Param n × Space ι) :=
  U p + g p.2 • (U (p.1,p.2+along j l)-U p)

lemma step_smooth {g : Space ι→ℝ} (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ U) (j : ι) (l : ℤ) :
    ContDiff ℝ ∞ (step U g j l) :=
  hu.add ((hg.comp contDiff_snd).smul ((hu.comp
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub hu))

lemma step_bound {g : Space ι→ℝ} (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ U)
    (h : Rapid.Size g r d) (e : Rapid.Size U r δ) (j : ι) (l : ℤ) :
    Rapid.Size (step U g j l) r ((1+2^r*d*2)*δ) := by
  let L := ContinuousLinearMap.snd ℝ (Param n) (Space ι)
  let V := fun p : Param n × Space ι => U (((0:Param n),along j l)+p)
  have a : ContDiff ℝ ∞ V := hu.comp (contDiff_const.add contDiff_id)
  have b : Rapid.Size V r δ := by
    intro z i hi
    unfold V;rw [iteratedFDeriv_comp_add_left]
    exact e _ i hi
  have c : Rapid.Size (V-U) r (δ+δ) := by
    intro z i hi
    rw [iteratedFDeriv_sub_apply (a.of_le (by simp)).contDiffAt (hu.of_le (by simp)).contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (b z i hi) (e z i hi))
  have t : step U g j l = U+(g ∘ L) • (V-U) := by
    funext p;rcases p with ⟨p,z⟩
    simp [step,L,V,add_comm]
  rw [t]
  exact Gauge.resize (Gauge.add hu ((hg.comp L.contDiff).smul (a.sub hu)) e
    (Gauge.scalar_size (hg.comp L.contDiff) (a.sub hu)
      (Gauge.pre (ContinuousLinearMap.norm_snd_le ..) hg h) c)) le_rfl
    (le_of_eq (by ring))

def patch (X Y : Stage ι I) (j : ι) (ρ : ℝ) (U : Joint ι n) (p : Param n × Space ι) :=
  step U (gate X Y j ρ) j (jump X Y p.2 j) p

lemma patch_local (X Y : Stage ι I) (j : ι) (h : 0<ρ) (b : ρ≤1/4)
    (p : Param n × Space ι) :
    patch X Y j ρ U =ᶠ[𝓝 p] step U (gate X Y j ρ) j (jump X Y p.2 j) := by
  filter_upwards [continuousAt_snd (p:=p) (Metric.ball_mem_nhds _ (_root_.half_pos h))] with q e
  by_cases u : jump X Y p.2 j=jump X Y q.2 j
  · rw [u];rfl
  · change dist q.2 p.2<ρ/2 at e
    rw [dist_eq_norm] at e
    simp only [patch,step,gate_jump X Y j h b u e.le,zero_smul]

lemma patch_smooth (X Y : Stage ι I) (j : ι) (h : 0<ρ) (b : ρ≤1/4)
    (hu : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (patch X Y j ρ U) := by
  rw [contDiff_iff_contDiffAt]
  exact fun p => (step_smooth (gate_smooth X Y j h b) hu _ _).contDiffAt.congr_of_eventuallyEq
    (patch_local X Y j h b p)

lemma patch_bound (X Y : Stage ι I) (j : ι) (h : 0<ρ) (b : ρ≤1/4)
    (hu : ContDiff ℝ ∞ U) (hg : Rapid.Size (gate X Y j ρ) r d) (e : Rapid.Size U r δ) :
    Rapid.Size (patch X Y j ρ U) r ((1+2^r*d*2)*δ) := by
  intro p i hi
  rw [((patch_local X Y j h b p).iteratedFDeriv (𝕜:=ℝ) i).eq_of_nhds]
  exact step_bound (gate_smooth X Y j h b) hu hg e _ _ _ _ hi

lemma patch_exact {t : Param n} (h : Link X Y) (j : ι)
    (u : Deckwise X ρ (fun z => U (t,z))) (z : Space ι) :
    patch X Y j ρ U (t,z)=U (t,z+along j (jump X Y z j)) := by
  rw [patch,step]
  by_cases a : j∈X.reserved
  · by_cases b : hit X j ρ z
    · have e := u _ a _ b (jump X Y z j)
      change U _=U _ at e
      rw [e,sub_self,smul_zero,add_zero]
    · rw [gate_one h b,one_smul,add_sub_cancel]
  · rw [jump_zero h a,along_zero,add_zero,sub_self,smul_zero,add_zero]


end HaefligerThurston.Fourier.Vertical
