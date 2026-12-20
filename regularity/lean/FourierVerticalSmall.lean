import FourierVerticalSelected
/-!
# A closed formula for small readings, including unbased input palettes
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

open Graph

def Patched (X : Stage ι I) (δ : ℝ) (f : FinPlot ι n) :=
  ∀ j∈X.reserved, ∀ z, hit X j δ z → ∀ l, Align f.val f.val z (z+along j l)

lemma Fits.patch (e : Fits X f) : Patched X X.gap f := fun _ a _ h l => e _ _ (h.line a l)

lemma Patched.align (h : Patched X δ f) {x y : Space ι} (k : Periods X δ x y) :
    Align f.val f.val x y := k.rel (Align.refl _) (fun a b => a.trans b) h

lemma Develop.based (e : Develop X Y f g) (h : Link X Y) (k : Fits X f)
    (p : Patched X δ f) (z y : Space ι) (d : ∀ t, ‖f.val t y-Sheet.change Y.anchor X.anchor z‖≤δ)
    (t : Point n) :
    g.val t (y-delta X Y z)=f.val t y-delta X Y z := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  apply trajectory (u:=f) (v:=g)
  intro s
  let x := f.val s y + -delta X Y z
  apply Align.trans _ (e.aligned h k x).symm
  have a : ‖x-z‖≤δ := by
    unfold x
    rw [show f.val s y + -delta X Y z-z=f.val s y-Sheet.change Y.anchor X.anchor z
      by rw [change_eq];abel]
    exact d s
  have q := (p.align (delta_periods (x:=x) (y:=z) (ρ:=δ) h
    (fun j _ => by rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le (x-z) j).trans a))).symm
  rwa [show x+delta X Y z=f.val s y from neg_add_cancel_right ..] at q

lemma Develop.small (e : Develop X Y f g) (h : Link X Y) (k : Fits X f)
    (p : Patched X δ f) (d : ∀ t z, ‖f.val t z-z‖≤δ) (t : Point n) (z : Space ι) :
    g.val t z-z=f.val t (Sheet.change Y.anchor X.anchor z)-Sheet.change Y.anchor X.anchor z := by
  have a := e.based h k p z (Sheet.change Y.anchor X.anchor z) (fun s => d s _) t
  rw [delta,sub_sub_cancel] at a
  rw [a];abel

lemma Develop.raw {p q : Point n→Equiv.Perm (Space ι)} (e : Develop X Y f g) (h : Link X Y)
    (k : Fits X f) (b : Patched X δ f) (d : ∀ t z, ‖p t z-z‖≤δ)
    (w : ∀ t, f.val t=p t*(p (AffinePlot.last n))⁻¹)
    (m : ∀ t z, q t z-z=p t (Sheet.change Y.anchor X.anchor z)-Sheet.change Y.anchor X.anchor z)
    (t : Point n) : g.val t=q t*(q (AffinePlot.last n))⁻¹ := by
  let r := AffinePlot.last n
  apply Equiv.ext
  intro x
  obtain ⟨z,rfl⟩ := (q r).surjective x
  let y := Sheet.change Y.anchor X.anchor z
  have c (s : Point n) : q s z=p s y-delta X Y z := by
    rw [delta,sub_eq_iff_eq_add.mp (m s z)];unfold y;abel
  have a (s : Point n) : f.val s (p r y)=p s y := by
    rw [w,Equiv.Perm.mul_apply];exact congrArg _ ((p r).symm_apply_apply _)
  have j := e.based h k b z (p r y) (fun s => by rw [a];exact d s _) t
  rw [a,←c,←c] at j
  rw [j,Equiv.Perm.mul_apply]
  exact congrArg _ ((q r).symm_apply_apply z).symm



end HaefligerThurston.Fourier.Vertical
