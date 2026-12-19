import FourierVerticalCommute
/-!
# Literal composition, degeneracy and unit rules for every finite slot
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

namespace Actor
variable {v : Fin (m+1)→Point r} {w : Fin (m+1)→Point n}
    (u : Actor a X Y r) (i : I)

variable {p q : ℕ} (b : Actor a Y Z p) (c : Actor a X Z q)

lemma apply_comp (x : FinPlot ι n) (v : Fin (n+1)→Point r)
    (s : Fin (n+1)→Point p) (t : Fin (n+1)→Point q)
    (e : ∀ z, c.g i (bary t z)=b.g i (bary s z)*u.g i (bary v z)) :
    b.applyTo i s (u.applyTo i v x)=c.applyTo i t x := by
  apply same_plot zero_lt_one
  intro z y _ w
  rw [apply_travel,apply_travel,apply_travel,e,e]
  rfl

variable [Nonempty ι]

lemma execute_comp (hf : Fits X f) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n)
    (s : Fin (k+1)→Point p) (a : Fin (k+1)→Point m) (t : Fin (k+1)→Point q)
    (e : ∀ z, c.g i (bary t z)=b.g i (bary s z)*u.g i (bary v (bary a z))) :
    b.execute i (u.fits i hf v w) s a=c.execute i hf t (fun j => bary w (a j)) := by
  let v' := fun j => bary v (a j)
  let w' := fun j => bary w (a j)
  have h := u.commute i v' b.link (hf.pull w') (developed u.link (hf.pull w'))
    (developed c.link (hf.pull w'))
  have k := developed b.link ((u.fits i hf v w).pull a)
  have l : Develop Y Z ((u.execute i hf v w).pull a)
      (u.applyTo i v' (changePlot c.link (hf.pull w'))) := by
    rw [execute_pull];exact h
  rw [execute,k.unique l,execute]
  exact u.apply_comp i b c _ v' _ _ (fun z => by rw [e,bary_comp])

lemma execute_pull_left (hf : Fits X f) (v : Fin (m+1)→Point r)
    (w : Fin (m+1)→Point k) (a : Fin (k+1)→Point n) :
    u.execute i (hf.pull a) v w=u.execute i hf v (fun j => bary a (w j)) := by
  rw [execute,execute]
  apply congrArg
  have h (x y : FinPlot ι m) (e : x=y) (l : Fits X x) (r : Fits X y) :
      changePlot u.link l=changePlot u.link r := by subst y;rfl
  exact h _ _ (FiniteSlot.Plot.pull_comp _ _ _) _ _

lemma execute_agree (c : Actor a X Y q) (hf : Fits X f)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) (t : Fin (m+1)→Point q)
    (e : ∀ z, c.g i (bary t z)=u.g i (bary v z)) :
    c.execute i hf t w=u.execute i hf v w := by
  apply same_plot zero_lt_one
  intro z y _ x
  rw [execute,execute,apply_travel,apply_travel,e,e]

lemma execute_unit (c : Actor a X X r) (hf : Fits X f)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) (e : ∀ z, c.g i (bary v z)=1) :
    c.execute i hf v w=f.pull w := by
  have h := (developed c.link (hf.pull w)).unique (Develop.identity X _)
  rw [execute,h]
  apply same_plot zero_lt_one
  intro z y _ x
  rw [apply_travel,e,e]
  rfl

end Actor

end HaefligerThurston.Fourier.Vertical
