import FourierSlotFrames
/-!
# Membership of every compressed distinguished difference in its original strip layer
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


omit [DecidableEq ι] in
lemma only_reserved {z : Room R} (h : z.1=0) (e : i∉R) : (split R).symm z i=0 := by
  change (if f : i∈R then z.2.1 ⟨i,f⟩/2 else z.1 ⟨i,f⟩)=0
  rw [dite_eq_right e,h];rfl

omit [DecidableEq ι] in
lemma perpendicular (u : Direction I R) (t : I) {z : Room R} (h : z.1=0) :
    ⟪(u.axis t).vector,(split R).symm z⟫=0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : i∈R
  · rw [u.fixed _ _ e,inner_zero_left]
  · rw [only_reserved h e,inner_zero_right]

lemma centered (M : Localize.Markers ι N) (a : ι→ℝ) (i : ι) :
    (data I M a R).Centered (views (I:=I) (R:=R) i) := by
  intro k t u
  exact (probe_first _ _ _).trans (perpendicular _ _ rfl)

lemma observe (u : Direction I R) (t : I) (i : ι) (a : ι→ℝ) (z : Space ι) :
    ((views i u).e t (chart a R z)).1=⟪(u.axis t).vector,z⟫ := by
  change (probe R (u.axis t) i (split R z+offset a R)).1=_
  rw [probe_first,map_add,ContinuousLinearEquiv.symm_apply_apply,inner_add_right,
    perpendicular _ _ (show (offset a R).1=0 from rfl),add_zero]

def span (a : ι→ℝ) (R : Set ι) :=
  ‖(split R).toContinuousLinearMap‖*Slot.size ι + ‖offset a R‖ + Slot.size ι

lemma size_nonneg (ι : Type) [Fintype ι] : 0≤Slot.size ι := by unfold Slot.size;positivity

omit [DecidableEq ι] in
lemma covers_strip (a : ι→ℝ) (R : Set ι) : Slot.size ι ≤ span a R :=
  le_add_of_nonneg_left (add_nonneg (mul_nonneg (norm_nonneg _) (size_nonneg _)) (norm_nonneg _))

omit [DecidableEq ι] in
lemma bound (a : ι→ℝ) (R : Set ι) {x : Space ι} (e : ‖x‖≤Slot.size ι) :
    ‖chart a R x‖ ≤ span a R :=
  (norm_add_le ..).trans ((add_le_add
    (((split R).toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left e (norm_nonneg _))) le_rfl).trans
      (le_add_of_nonneg_right (size_nonneg _)))

lemma allowed (u : Direction I R) (t : I) (i : ι)
    (ha : ∀ j, a j∈Set.Ioc (-1:ℝ) 0) (s : Finset (Direction I R))
    (h : z∈tube M a R (u.axis t) (W.val t)) :
    chart a R z∈(data I M a R).allowed (views i) u s W (span a R) (band N/4) t := by
  obtain ⟨c,hc⟩ := roomy ha h.2.2
  refine ⟨bound _ _ h.1,⟨c,fun j => ?_⟩,Or.inl ?_⟩
  · rw [value];exact hc _ j.property
  · rw [observe,Real.norm_eq_abs]
    exact h.2.1.trans (mul_le_mul_of_nonneg_left (covers_strip _ _) (exp_pos _).le)

theorem charted (u : Direction I R) (i : ι)
    (ha : ∀ j, a j∈Set.Ioc (-1:ℝ) 0) (s : Finset (Direction I R)) (W : ThinArray.Witness β) :
    ∃ r : ℝ, 0≤r ∧ ∀ t, Set.MapsTo (chart a R) (tube M a R (u.axis t) (W.val t))
      ((((data I M a R).layers (views i) u β).patch s).area.zone W r t) := by
  obtain ⟨r,hr,v⟩ := (data I M a R).outer (views i) u (data_bounded I M a R) (centered M a i)
    s W ((size_nonneg _).trans (covers_strip a R))
      (div_pos (spaced N).pos (by norm_num : (0:ℝ)<4))
  exact ⟨r,hr,fun t _ h => v _ (allowed _ _ _ ha _ h)⟩

end Boxes

end HaefligerThurston.Fourier.Slot
