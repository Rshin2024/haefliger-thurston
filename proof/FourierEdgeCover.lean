import FourierEdgeClip
/-!
# A finite cover and exact elimination of one projected patch
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Metric

def near (p : Space ι) (ρ : ℝ) := project '' (ball p (ρ/2))

def reach (L : List (Space ι)) (ρ : ℝ) := ⋃ p∈L, near p ρ

lemma open_project (ι : Type) [Fintype ι] : IsOpenMap (project (ι:=ι)) := by
  let f := fun (_ : ι) (x : ℝ) => (x : UnitAddCircle)
  have ho (i : ι) : IsOpenMap (f i) := QuotientAddGroup.isOpenMap_coe
  have hs (i : ι) : Function.Surjective (f i) := QuotientAddGroup.mk_surjective
  have hh := IsOpenMap.piMap (f:=f) ho (Eventually.of_forall hs)
  exact hh.comp (PiLp.homeomorph 2 (fun _ : ι => ℝ)).isOpenMap

lemma cover (ι : Type) [Fintype ι] (h : 0<ρ) :
    ∃ L : List (Space ι), reach L ρ = Set.univ := by
  obtain ⟨P,hP⟩ := (isCompact_univ (X:=Graph.Ω ι)).elim_finite_subcover
    (fun p : Space ι => near p ρ) (fun _ => open_project ι _ isOpen_ball)
    (by
      intro y _
      obtain ⟨x,rfl⟩ := (project_quotient ι).surjective y
      exact Set.mem_iUnion.mpr ⟨x,x,mem_ball_self (half_pos h),rfl⟩)
  refine ⟨P.toList,Set.eq_univ_of_univ_subset ?_⟩
  simpa only [reach,Finset.mem_toList] using hP

lemma reach_cons (p : Space ι) (L : List (Space ι)) :
    reach (p::L) ρ = near p ρ ∪ reach L ρ := by
  simp only [reach,List.mem_cons,Set.iUnion_iUnion_eq_or_left]

lemma fixed_project {x y : Space ι} (h : project x=project y)
    (e : action g x=x) : action g y=y := by
  let z : Deck ι := ⟨y-x,period_fiber h.symm⟩
  have hy : y=z.val+x := (sub_add_cancel _ _).symm
  rw [hy,action_deck,e]

variable {p : Space ι} {f : Pieces ι} {hρ : 0<ρ}
    (hf : ∀ x, Rapid.act f.val x=clip hρ p g x+x)
include hf

lemma insert_zero {x : Space ι} (e : Rapid.act f.val x≠x) :
    ‖x‖ < ρ ∧ action g (p+x)≠p+x := by
  constructor
  · by_contra! h
    exact e (by rw [hf,clip_out _ _ _ h,zero_add])
  · intro h
    exact e (by rw [hf,clip,displacement,Pi.sub_apply,h,id_eq,sub_self,smul_zero,zero_add])

lemma insert_preserves (q : Fixed E g) : Fixed E (insert p f) := by
  intro x hx
  by_contra a
  obtain ⟨y,h,e⟩ := insert_local _ _ a
  exact (insert_zero hf h).2 (q _ (e ▸ hx))

lemma remove (h : ρ≤1/8) : Fixed (near p ρ) ((insert p f)⁻¹*g) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := hx
  apply fixed_project e
  rw [mem_ball,dist_eq_norm] at hy
  have a : action (insert p f) y=action g y := by
    rw [insert_near _ _ (by linarith),hf,clip_in _ _ _ hy.le]
    rw [displacement,Pi.sub_apply,id_eq,show p+(y-p)=y by abel]
    abel
  rw [action_mul,Function.comp_apply,←a,action_inv]


end HaefligerThurston.Fourier.Edge
