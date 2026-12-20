import FourierVerticalFields
/-!
# Conjugation by a uniform linear ratio with bounded nonlinear displacement
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {F G : Map ι I n} {W : Witness a}

lemma Vanishes.product (h : Vanishes a F) (k : Vanishes a G) : Vanishes a (F*G) := by
  obtain ⟨w,U,b,e⟩ := h
  obtain ⟨v,V,c,t⟩ := k
  let L := ContinuousLinearMap.inr ℝ (Param n) (Space ι)
  have d := c.relax (w.right v)
  refine ⟨w.meet v,_,((b.relax (w.left v)).compose (d.post L)).add d,?_⟩
  filter_upwards [e,t] with i p q
  intro s z
  have g : (L ∘ V i + (id : Param n × Space ι → Param n × Space ι)) (s.val,z)=(s.val,G i s z) := by
    rw [Pi.add_apply,Function.comp_apply,q]
    exact Prod.ext (zero_add _) (sub_add_cancel _ _)
  rw [Pi.add_apply,Function.comp_apply,g,p,q,sub_add_sub_cancel]
  rfl

lemma Vanishes.pull (h : Vanishes a F) (v : Fin (m+1)→Point n) :
    Vanishes a (fun i s => F i (bary v s)) := by
  obtain ⟨w,p⟩ := h
  exact ⟨w,p.pull v⟩

namespace Actor
variable (u : Actor a X Y r)

def turned (F : Map ι I n) : Map ι I n :=
  fun i t => u.g i (AffinePlot.last r) * F i t * (u.g i (AffinePlot.last r))⁻¹

lemma both_bound : ∃ C, 1≤C ∧ ∀ i, ‖(u.L i).toContinuousLinearMap‖≤C ∧
    ‖(u.L i).symm.toContinuousLinearMap‖≤C := by
  obtain ⟨C,b⟩ := u.regular.bounded
  exact ⟨max C 1,le_max_right ..,fun i => ⟨(b i).1.trans (le_max_left ..),
    (b i).2.trans (le_max_left ..)⟩⟩

def liftRatio (n : ℕ) (i : I) :=
  (ContinuousLinearMap.id ℝ (Param n)).prodMap (u.L i).symm.toContinuousLinearMap

lemma lift_bound (n : ℕ) : ∃ C, 0≤C ∧ ∀ i, ‖u.liftRatio n i‖≤C := by
  obtain ⟨C,h,t⟩ := u.both_bound
  refine ⟨C,by linarith,fun i => ContinuousLinearMap.opNorm_le_bound _ (by linarith) ?_⟩
  intro p
  change ‖(p.1,(u.L i).symm p.2)‖≤_
  rw [Prod.norm_def,Prod.norm_def p]
  exact max_le ((le_max_left ..).trans (le_mul_of_one_le_left (by positivity) h))
    (((u.L i).symm.toContinuousLinearMap.le_opNorm p.2).trans
      (mul_le_mul (t i).2 (le_max_right ..) (norm_nonneg _) (by linarith)))

lemma moderate (W : Witness a) : Rapid.Moderate W.val
    (fun i => ‖(u.L i).toContinuousLinearMap‖) := by
  obtain ⟨C,h,t⟩ := u.both_bound
  exact ⟨fun _ => norm_nonneg _,C,0,by linarith,le_rfl,fun i => by simpa using (t i).1⟩

lemma turn (h : Vanishes a F) : Vanishes a (u.turned F) := by
  obtain ⟨W,U,p,e⟩ := h
  let L := ContinuousLinearMap.inr ℝ (Param n) (Space ι)
  let M := ContinuousLinearMap.snd ℝ (Param n) (Space ι)
  let b := fun i => L ∘ inverseAt u.L u.g i ∘ M
  have v := ((limited u.regular.direct).snd n).difference (p.post L)
  have w := Placement.Linear.Initial.post p _ (u.moderate W)
  have hb : Limited b := (limited u.regular.reverse).lift n
  refine ⟨W,_,linear_shift (w.add v) hb (u.lift_bound n),?_⟩
  filter_upwards [e] with i t
  intro s z
  let g := u.g i (AffinePlot.last r)
  let x := g.symm z
  let y := F i s x
  have a : (b i+⇑(u.liftRatio n i)) (s.val,z)=(s.val,x) := by
    change ((0:Param n),x-(u.L i).symm z)+(s.val,(u.L i).symm z)=_
    exact Prod.ext (zero_add _) (sub_add_cancel _ _)
  have k : (L ∘ U i+(id : Param n × Space ι → Param n × Space ι)) (s.val,x)=(s.val,y) := by
    rw [Pi.add_apply,Function.comp_apply,t]
    exact Prod.ext (zero_add _) (sub_add_cancel _ _)
  rw [Function.comp_apply,a,Pi.add_apply,Pi.sub_apply,Function.comp_apply,
    Function.comp_apply,k,t]
  change u.L i (y-x)+(g y-u.L i y-(g x-u.L i x))=g y-z
  rw [map_sub,show g x=z from g.apply_symm_apply _]
  abel

end Actor

end HaefligerThurston.Fourier.Vertical
