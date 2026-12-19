import FourierVerticalNormalize
import ReceiptTop
import PathsOfferPlaced
/-!
# Only the distinguished color survives on the central sheet
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

def primary (ι : Type) : ι→ℝ := fun _ => -(1/2:ℝ)

lemma primary_in {x : Space ι} (h : x∈supportBall ι) :
    Graph.Sheet.color (Graph.Sheet.index (primary ι) x)=∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro i e
  apply e
  apply (Graph.Sheet.box _ _ _).mpr
  have a : |x i|<1/8 := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.mp h)
  change x i∈Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ)+1)
  constructor <;> linarith [abs_lt.mp a]

lemma primary_ext (u : Pieces ι) {x : Space ι}
    (h : Graph.Sheet.color (Graph.Sheet.index (primary ι) x)=∅) :
    action (AffinePlot.Sheets.extend u) x=u.val.val x := by
  by_cases hx : Covered x
  · obtain ⟨v,e⟩ := hx
    have hv : v.val=0 := by
      ext i
      have a : Graph.Sheet.inside (primary ι) i x := by
        by_contra y
        exact Set.notMem_empty i (h ▸
          (show i∈Graph.Sheet.color (Graph.Sheet.index (primary ι) x) from y))
      have b := (Graph.Sheet.box _ _ _).mp a
      change x i∈Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ)+1) at b
      have c : |x i-v.val i| < 1/3 := by
        rw [←Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (x-v.val) i).trans_lt (by rwa [←dist_eq_norm])
      obtain ⟨l,u⟩ := integer_coord v i
      have d : (-1:ℝ)<l ∧ (l:ℝ)<1 := by constructor <;> linarith [b.1,b.2,abs_lt.mp c]
      have r : (-1:ℤ)<l ∧ l<1 := by exact_mod_cast d
      rw [show l=0 by omega,Int.cast_zero] at u
      exact u.symm
    rw [hv,dist_zero_right] at e
    exact extend_near u e
  have a : x∉supportBall ι := by
    intro y
    exact hx ⟨0,by simpa using ((mem_ball_zero_iff.mp y).trans
      (by norm_num : (1:ℝ)/8<1/3))⟩
  rw [extend_action,repeat_off _ hx]
  exact (fixes u x a).symm

lemma primary_step {F : Graph.Model ι (Fin (n+1))} {v : Point n→Pieces ι}
    (e : ∀ t, Graph.sample F id t=inclusion ι (v t))
    (h : ∀ s t, SmallLift (AffinePlot.Sheets.extend (v s*(v t)⁻¹)))
    (t : Point n) :
    Graph.Sheet.localLift (Graph.sample F id) t=
      AffinePlot.Sheets.extend (v t * (v (corner 0))⁻¹) := by
  apply (torus ι).selected_eq (h t (corner 0))
  rw [Graph.normalizeAt,e,e,←map_inv,←map_mul]
  rfl

lemma primary_paste {F : Graph.Model ι (Fin (n+1))} {v : Point n→Pieces ι}
    (e : ∀ t, Graph.sample F id t=inclusion ι (v t))
    (h : ∀ s t, SmallLift (AffinePlot.Sheets.extend (v s*(v t)⁻¹)))
    (t : Point n) (z : Space ι) :
    Graph.Sheet.paste (primary ι) Graph.Sheet.color
      (Graph.Color.plots (Sheets.primaryPaint F)) t z =
      (v t*(v (corner 0))⁻¹).val.val z := by
  rw [Graph.Sheet.paste,Graph.Sheet.stitch,Graph.Color.plots,Sheets.primaryPaint,Sheets.get_combine]
  by_cases a : Graph.Sheet.color (Graph.Sheet.index (primary ι) z)=∅
  · rw [ite_eq_left a,primary_step e h]
    exact primary_ext _ a
  rw [ite_eq_right a]
  have b : Graph.Sheet.localLift (fun _ : Point n => (1 : Actual ι)) t=1 := by
    apply (torus ι).selected_eq
    · intro x;simp [action_one]
    · rw [Graph.normalizeAt,map_one];simp
  change action (Graph.Sheet.localLift (fun _ : Point n => (1 : Actual ι)) t) z=_
  rw [b,action_one]
  exact (fixes _ z (fun v => a (primary_in v))).symm


end HaefligerThurston.Fourier.Root
