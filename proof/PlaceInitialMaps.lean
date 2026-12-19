import PlaceInitialScale

/-!
# Exact cancellation of release followed by the initial linear chart
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot Set Real Filter Metric
open ThinArray.Internal.Comparison (plot_at)
open Assembly.Rates (Dominates)

variable {I D P E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {a b : Weight I} {n p : ℕ}

def weightInclusion (e : Dominates a.val b.val) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Model.Map (family a D P) (family b D P) where
  f x := ⟨x.val,by
    obtain ⟨u,hu⟩ := x.property
    exact ⟨⟨u.val,u.nonneg,u.faster.trans e⟩,plot_at hu le_rfl⟩⟩
  based _ := rfl
  pull _ _ := rfl

def linearFamily (e : I → (D × P) ≃L[ℝ] (E × F))
    (h : ∀ n, ∀ x : Simplex a D P n, ∃ v : Witness b,
      PlotOver v (fun i => changed (e i) (x.val i))) :
    Model.Map (family a D P) (family b E F) where
  f x := ⟨_,h _ x⟩
  based _ := Simplex.ext fun i => (linearMap (e i)).based _
  pull x u := Simplex.ext fun i => (linearMap (e i)).pull (x.val i) u

lemma slot_inclusion (e : Dominates a.val b.val) (x : (family a D P).A) :
    (slots b D P).eval ((weightInclusion e D P).linear x) = (slots a D P).eval x := by
  apply Model.on_gen (f:=(slots b D P).eval.comp (weightInclusion e D P).linear)
  intro n v
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  exact funext fun i => (readSlots_gen _ i).trans (readSlots_gen _ i).symm

lemma slot_linear {e : I → (D × P) ≃L[ℝ] (E × F)}
    (h : ∀ n, ∀ x : Simplex a D P n, ∃ v : Witness b,
      PlotOver v (fun i => changed (e i) (x.val i))) (z : (family a D P).A) (i : I) :
    (slots b E F).eval ((linearFamily e h).linear z) i =
      (linearMap (e i)).linear ((slots a D P).eval z i) := by
  apply Model.on_gen (f:=(evaluate b E F i).linear.comp (linearFamily e h).linear)
    (g:=(linearMap (e i)).linear.comp (evaluate a D P i).linear)
  intro n x
  simp only [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  rfl

namespace Scales

variable (s : Scales a b)

def restore (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Model.Map (family a ℝ (D × P)) (family b (ℝ × D) P) :=
  linearFamily (fun i => shrink D P (s.total i)) (fun _ x => by
    obtain ⟨u,hu⟩ := x.property
    exact ⟨_,s.restore_over hu⟩)

def release (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Model.Map (family a (ℝ × D) P) (family a ℝ (D × P)) :=
  linearFamily (fun i => (shrink D P (s.total i)).symm) (fun _ x => by
    obtain ⟨u,hu⟩ := x.property
    exact ⟨_,s.release_over hu⟩)

lemma release_at (x : (family a (ℝ × D) P).A) (i : I) :
    (slots a ℝ (D × P)).eval ((s.release D P).linear x) i =
      (linearMap (shrink D P (s.total i)).symm).linear ((slots a (ℝ × D) P).eval x i) :=
  slot_linear _ _ _

lemma restore_at (x : (family a ℝ (D × P)).A) (i : I) :
    (slots b (ℝ × D) P).eval ((s.restore D P).linear x) i =
      (linearMap (shrink D P (s.total i))).linear ((slots a ℝ (D × P)).eval x i) :=
  slot_linear _ _ _

theorem restore_release (z : (family a (ℝ × D) P).A) :
    (s.restore D P).linear ((s.release D P).linear z) =
      (weightInclusion s.dominates (ℝ × D) P).linear z := by
  apply Model.on_gen (f:=(s.restore D P).linear.comp (s.release D P).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,Model.Map.linear_gen]
  apply congrArg Model.gen
  apply Simplex.ext
  intro i
  exact Plot.ext (fun t => linear_cancel (shrink D P (s.total i)).symm ((x.val i).val t))

theorem restore_release_class (z : (family a (ℝ × D) P).complex.H p) :
    (s.restore D P).chain.map p ((s.release D P).chain.map p z) =
      (weightInclusion s.dominates (ℝ × D) P).chain.map p z := by
  obtain ⟨x,rfl⟩ := (family a (ℝ × D) P).complex.cls_surj _ z
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((family b (ℝ × D) P).complex.cls p) (Subtype.ext (s.restore_release x.val))

end Scales
end HaefligerThurston.Placement.Linear.Initial
