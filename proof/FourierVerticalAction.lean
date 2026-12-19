import FourierVerticalRotate
/-!
# An actual operation on enlarged entries with estimates, exact units, restrictions and composition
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

variable [DecidableEq ι] [Nonempty ι]
namespace Actor
variable (u : Actor a X Y r) (x : X.Entry a n)

lemma output_vanishes (v : Fin (n+1)→Point r) : Vanishes a (u.output x v) := by
  have p : Vanishes a (relative u.g) := u.regular.rapid
  have e := (p.pull v).product (u.turn (u.revised_rapid x))
  convert e using 1
  funext i t
  simp only [Pi.mul_apply,output,combine,turned,relative,←mul_assoc,inv_mul_cancel_right]

lemma carries (v : Fin (n+1)→Point r) :
    ∃ p : (Y.model a).Plot n, represent p (fun i => u.applyTo i v (u.revised x i)) :=
  (u.output_guard x v).germ (u.output_vanishes x v) (fun i => u.combine_valid i v _)

def act (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) : Y.Entry a m where
  germ := (u.carries (x.pull w) v).choose
  slot i := u.execute i (x.allowed i) v w
  rep := (u.carries (x.pull w) v).choose_spec
  allowed i := u.fits i (x.allowed i) v w

lemma slot (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) (i : I) :
    (u.act x v w).slot i=u.execute i (x.allowed i) v w := rfl

lemma act_pull (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n)
    (d : Fin (k+1)→Point m) :
    (u.act x v w).pull d=u.act x (fun j => bary v (d j)) (fun j => bary w (d j)) :=
  FiniteSlot.Full.Entry.ext (fun i => u.execute_pull i (x.allowed i) v w d)

lemma act_pull_left (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point k)
    (d : Fin (k+1)→Point n) :
    u.act (x.pull d) v w=u.act x v (fun j => bary d (w j)) :=
  FiniteSlot.Full.Entry.ext (fun i => u.execute_pull_left i (x.allowed i) v w d)

variable {p q : ℕ}

lemma act_comp (b : Actor a Y Z p) (c : Actor a X Z q) (v : Fin (m+1)→Point r)
    (w : Fin (m+1)→Point n) (s : Fin (k+1)→Point p)
    (d : Fin (k+1)→Point m) (t : Fin (k+1)→Point q)
    (e : ∀ i z, c.g i (bary t z)=b.g i (bary s z)*u.g i (bary v (bary d z))) :
    b.act (u.act x v w) s d=c.act x t (fun j => bary w (d j)) :=
  FiniteSlot.Full.Entry.ext (fun i => u.execute_comp i b c (x.allowed i) v w s d t (e i))

lemma act_agree (c : Actor a X Y q) (v : Fin (m+1)→Point r)
    (w : Fin (m+1)→Point n) (t : Fin (m+1)→Point q)
    (e : ∀ i z, c.g i (bary t z)=u.g i (bary v z)) :
    c.act x t w=u.act x v w :=
  FiniteSlot.Full.Entry.ext (fun i => u.execute_agree i c (x.allowed i) v w t (e i))

lemma act_unit (c : Actor a X X r) (v : Fin (m+1)→Point r)
    (w : Fin (m+1)→Point n) (e : ∀ i z, c.g i (bary v z)=1) :
    c.act x v w=x.pull w :=
  FiniteSlot.Full.Entry.ext (fun i => c.execute_unit i (x.allowed i) v w (e i))

end Actor

end HaefligerThurston.Fourier.Vertical
