import FourierVerticalSlices
import AffinePlotTight
/-!
# From local seam charts to ordinary periodicity for every sufficiently short transition
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

def Fits (X : Stage ι I) (f : FinPlot ι n) := (FiniteSlot.periodic (line X.tag)).fits f

lemma Fits.pull (h : Fits X f) (v : Fin (m+1)→Point n) : Fits X (f.pull v) :=
  fun x y e => sample_align (h x y e) v

def beat (f : FinPlot ι n) (s t : Point n) (z : Space ι) := travel f.val s t z-z

lemma beat_diag (f : FinPlot ι n) (t : Point n) (z : Space ι) : beat f t t z=0 := by
  rw [beat,travel,Equiv.apply_symm_apply,sub_self]

lemma beat_sum (f : FinPlot ι n) (s t u : Point n) (z : Space ι) :
    beat f s t (beat f t u z+z)+beat f t u z=beat f s u z := by
  simp only [beat,travel,sub_add_cancel,Equiv.symm_apply_apply,sub_add_sub_cancel]

lemma beat_pull (f : FinPlot ι n) (v : Fin (m+1)→Point n) (s t : Point m) :
    beat (f.pull v) s t=beat f (bary v s) (bary v t) := by
  funext z
  simp only [beat,travel,FiniteSlot.Plot.pull_apply]
  exact congrArg (·-z) (congrArg (f.val (bary v s))
    ((f.val (v (Fin.last m))).symm_apply_apply _))

structure Brief (X : Stage ι I) (f : FinPlot ι n) (s t : Point n) : Prop where
  small : ∀ z, ‖beat f s t z‖≤slack X
  deck : Deckwise X (2*slack X) (beat f s t)

lemma Fits.survives (h : Fits X f) (hr : ρ+ε≤X.gap) (e : ∀ t z, ‖f.val t z-z‖ ≤ ε) (t : Point n) :
    Deckwise X ρ (fun z => f.val t z-z) := by
  intro j a z u l
  have w : f.val t (z+along j l)=f.val t z+along j l := by
    apply trajectory (u:=f) (v:=f)
    intro p
    exact h _ _ (((u.near (e p z)).mono hr).line a l)
  dsimp only;rw [w,add_sub_add_right_eq_sub]

lemma Fits.short_collar (h : Fits X f) (he : 0<ε) (hr : ρ+ε≤X.gap) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s t, dist s t≤δ → (∀ z, ‖beat f s t z‖≤ε) ∧ Deckwise X ρ (beat f s t) := by
  obtain ⟨F,v,b⟩ := f.valid
  obtain ⟨C,c⟩ := v.forward.size 1
  have hb := (c 0).nonneg
  let δ := ε/(C+1)
  have hd : 0<δ := div_pos (he) (by positivity)
  have cost (s t : Point n) (a : dist s t≤δ) (z : Space ι) :
      ‖beat f s t z‖≤ε := by
    let q := (f.val t).symm z
    have g := lipschitzWith_of_nnnorm_fderiv_le (C:=⟨C,hb⟩)
      (v.forward.smooth.differentiable (by simp)) (fun x => ((c x).next).value)
    have l := g.norm_sub_le (s.val,q) (t.val,q)
    have k : ‖((s.val,q)-(t.val,q))‖=dist s t := by
      simp [Prod.norm_def,Subtype.dist_eq,dist_eq_norm]
    rw [k,FiniteSlot.shift,FiniteSlot.shift,b,b,sub_sub_sub_cancel_right] at l
    have u : f.val t q=z := Equiv.apply_symm_apply ..
    change ‖f.val s q-f.val t q‖≤ C*dist s t at l
    rw [u] at l
    exact l.trans ((mul_le_mul_of_nonneg_left a hb).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ (ε) (by positivity : C+1≠0))))
  refine ⟨δ,hd,fun s t e => ⟨cost s t e,?_⟩⟩
  let v : Fin (1+1)→Point n := fun i => if i=0 then s else t
  have l : v (Fin.last 1)=t := by simp [v,Fin.last]
  have u (r : Point 1) (z : Space ι) : ‖(f.pull v).val r z-z‖≤ε := by
    rw [FiniteSlot.Plot.pull_apply,l]
    apply cost
    rw [dist_comm]
    apply AffinePlot.Stairs.bary_near
    intro i
    unfold v
    split
    · exact (dist_comm _ _).le.trans e
    · exact (dist_self _).le.trans hd.le
  have g := (h.pull v).survives hr u (corner 0)
  simp only [FiniteSlot.Plot.pull_apply,bary_corner,l,show v 0=s from ite_eq_left rfl] at g
  exact g



lemma Fits.periodic (h : Fits X f) (e : ∀ t z, ‖f.val t z-z‖ ≤ slack X) (t : Point n) :
    Deckwise X (2*slack X) (fun z => f.val t z-z) :=
  h.survives (by linarith [slack_bound X,slack_pos X]) e t

lemma Fits.short (h : Fits X f) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s t, dist s t≤δ → Brief X f s t := by
  obtain ⟨δ,d,k⟩ := h.short_collar (ρ:=2*slack X) (slack_pos X)
    (by linarith [slack_bound X,slack_pos X])
  exact ⟨δ,d,fun s t h => ⟨(k s t h).1,(k s t h).2⟩⟩

end HaefligerThurston.Fourier.Vertical
