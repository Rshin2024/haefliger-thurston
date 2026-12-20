import FourierEdgeBound
/-!
# Isometric chart translation and equivariant extension from every local ball
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

def translation (p : Space ι) : Lifts ι := by
  let t : Equiv.Perm (Space ι) :=
    ⟨fun x => p+x,fun x => x-p,fun x => by dsimp only;abel,fun x => by dsimp only;abel⟩
  refine ⟨t,contDiff_const.add contDiff_id,contDiff_id.sub contDiff_const,?_,?_⟩
  · intro z x
    exact add_left_comm _ _ _
  · intro x
    change 0<(fderiv ℝ (fun x : Space ι => p+x) x).det
    rw [fderiv_const_add]
    change 0<(fderiv ℝ id x).det
    rw [det_id]
    exact zero_lt_one

def insert (p : Space ι) : Pieces ι →* Lifts ι :=
  (MulAut.conj (translation p)).toMonoidHom.comp AffinePlot.Sheets.extend

lemma insert_act (p : Space ι) (f : Pieces ι) (x : Space ι) :
    action (insert p f) x = p+action (AffinePlot.Sheets.extend f) (x-p) := rfl

lemma insert_near (p : Space ι) (f : Pieces ι) {x : Space ι} (e : ‖x-p‖ < 1/3) :
    action (insert p f) x = p+Rapid.act f.val (x-p) := by
  rw [insert_act,extend_near _ e]

lemma insert_off (p : Space ι) (f : Pieces ι) {x : Space ι}
    (e : ¬ Covered (x-p)) : action (insert p f) x=x := by
  rw [insert_act,extend_action,repeat_off _ e]
  abel

lemma insert_displacement (p : Space ι) (f : Pieces ι) :
    displacement (insert p f) = fun x => displacement (AffinePlot.Sheets.extend f) (x-p) := by
  funext x
  rw [displacement,displacement,Pi.sub_apply,insert_act,Pi.sub_apply,id_eq,id_eq]
  abel

lemma insert_gauge (p : Space ι) (f : Pieces ι) (n : ℕ) :
    torusGauge (insert p f) n ≤ Rapid.gauge f.val n := by
  apply torusGauge_le
  rw [insert_displacement,←extension_gauge]
  intro x j hj
  rw [iteratedFDeriv_comp_sub]
  exact Tame.size _ _ (x-p) _ hj

lemma insert_near_deck (p : Space ι) (f : Pieces ι) {x : Space ι} (z : Deck ι)
    (e : dist (x-p) z.val<1/3) :
    action (insert p f) x = p + (z.val + Rapid.act f.val (x-p-z.val)) := by
  rw [insert_act,extend_action,repeat_near _ _ e]

lemma insert_local (p : Space ι) (f : Pieces ι) {x : Space ι}
    (e : action (insert p f) x≠x) :
    ∃ y : Space ι, Rapid.act f.val y≠y ∧ project x=project (p+y) := by
  by_cases h : Covered (x-p)
  · obtain ⟨z,hz⟩ := h
    refine ⟨x-p-z.val,?_,?_⟩
    · intro a
      rw [insert_near_deck _ _ z hz,a] at e
      exact e (by abel)
    · have a : x = z.val+(p+(x-p-z.val)) := by abel
      exact (congrArg project a).trans (project_deck _ _)
  · exact (e (insert_off _ _ h)).elim


end HaefligerThurston.Fourier.Edge
