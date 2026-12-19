import FourierVerticalTransfer
/-!
# The small rectangle identity for genuine transported increments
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


def advance (X Y : Stage ι I) (f : FinPlot ι n) (s t : Point n) (z : Space ι) :=
  beat f s t (Graph.Sheet.change Y.anchor X.anchor z)+z

lemma advance_diag (X Y : Stage ι I) (f : FinPlot ι n) (t : Point n) (z : Space ι) :
    advance X Y f t t z=z := by rw [advance,beat_diag,zero_add]

lemma advance_pair (h : Link X Y) {s t u : Point n}
    (b : Brief X f s t) (c : Brief X f t u) (z : Space ι) :
    advance X Y f s t (advance X Y f t u z)=advance X Y f s u z := by
  let x := Graph.Sheet.change Y.anchor X.anchor z
  let y := advance X Y f t u z
  have a : ‖y-z‖≤2*slack X := by
    unfold y advance
    rw [add_sub_cancel_right]
    exact (c.small _).trans (by linarith [slack_pos X])
  have u₀ : y+delta X Y z=beat f t u x+x := by
    change beat f t u x+z+delta X Y z=_
    rw [add_assoc,←change_eq]
  change beat f s t (Graph.Sheet.change Y.anchor X.anchor y) + (beat f t u x+z) = _
  rw [b.deck.transport h a,u₀,←add_assoc,beat_sum];rfl

structure Window (X : Stage ι I) (f : FinPlot ι n) (δ : ℝ) : Prop where
  pos : 0<δ
  close : ∀ s t, dist s t ≤ δ → Brief X f s t

def Trace (X Y : Stage ι I) (f : FinPlot ι n) (δ : ℝ) (s : Tick) (g : FinPlot ι n) :=
  ∀ p q, dist p q≤δ → ∀ z, travel g.val p q z=advance X Y f (route s p) (route s q) z

lemma Trace.base (X Y : Stage ι I) (f : FinPlot ι n) (δ : ℝ) :
    Trace X Y f δ 0 FiniteSlot.Plot.base := by
  intro p q _ z
  rw [route_start,route_start,advance_diag]
  rfl

lemma Trace.move (h : Link X Y) (d : Window X f δ) {s t : Tick} (k : 2*|s.val-t.val|≤δ)
    (a : Trace X Y f δ t g) {u : Point n→Equiv.Perm (Space ι)} (v : Valid u)
    (e : ∀ p z, u p z=advance X Y f (route s p) (route t p) z) :
    ∃ w, Trace X Y f δ s w := by
  have b : u (AffinePlot.last n) = 1 := by
    apply Equiv.ext;intro z
    rw [e,route_at,route_at,advance_diag];rfl
  let w : FinPlot ι n := ⟨u*g.val,v.mul g.valid,by rw [Pi.mul_apply,b,g.based,one_mul]⟩
  refine ⟨w,?_⟩
  intro p q l z
  let y := (u q).symm z
  have m (r : Point n) := d.close _ _ ((route_short s t r).trans k)
  have r (j) := d.close _ _ ((route_distance j p q).trans l)
  have zy : advance X Y f (route s q) (route t q) y=z := (e q y).symm.trans (Equiv.apply_symm_apply ..)
  change u p (travel g.val p q y)=_
  rw [e,a p q l,advance_pair h (m p) (r t),←advance_pair h (r s) (m q) y,zy]


end HaefligerThurston.Fourier.Vertical
