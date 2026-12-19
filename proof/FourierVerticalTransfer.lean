import FourierVerticalBrief
/-!
# Changing a finite set of period coordinates in a translated germ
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

structure Periods (X : Stage ι I) (ρ : ℝ) (x y : Space ι) : Prop where
  same : project x=project y
  moves : ∀ j, x j≠y j → j∈X.reserved ∧ hit X j ρ x

variable {x y : Space ι}

lemma Periods.rel (e : Periods X ρ x y) {R : Space ι→Space ι→Prop}
    (refl : ∀ p, R p p) (trans : ∀ {p q r}, R p q → R q r → R p r)
    (h : ∀ j∈X.reserved, ∀ z, hit X j ρ z → ∀ l, R z (z+along j l)) : R x y := by
  suffices ∀ s : Finset ι, ∀ z : Space ι, Periods X ρ z y → (∀ j∉s, z j=y j) → R z y from
    this Finset.univ x e (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ u
    rw [show z=y by ext j;exact u j (by simp)]
    exact refl _
  | @insert j s a ih =>
    intro z k u
    by_cases q : z j=y j
    · apply ih z k
      intro i e
      by_cases t : i=j
      · subst i;exact q
      · exact u i (by simp [t,e])
    obtain ⟨l,b⟩ := Graph.integers (x:=y j) (y:=z j) (congrFun k.same.symm j)
    have p (i) (d : i≠j) : (z+along j l) i=z i := by
      rw [PiLp.add_apply,along_ne d,add_zero]
    have r : (z+along j l) j=y j := by
      rw [PiLp.add_apply,along_same,b,add_sub_cancel]
    apply trans (h j (k.moves j q).1 z (k.moves j q).2 l)
    apply ih
    · refine ⟨(along_project ..).trans k.same,?_⟩
      intro i t
      have d : i≠j := by rintro rfl;exact t r
      obtain ⟨v,w⟩ := k.moves i ((p i d).symm ▸ t)
      exact ⟨v,w.along_add j l⟩
    · intro i e
      by_cases t : i=j
      · subst i;exact r
      exact (p i t).trans (u i (by simp [t,e]))

lemma Deckwise.same {u : Space ι→Space ι} (h : Deckwise X ρ u) (e : Periods X ρ x y) :
    u x=u y :=
  e.rel (R:=fun x y => u x=u y) (fun _ => rfl) (fun h k => h.trans k)
    (fun _ a _ b l => (h _ a _ b l).symm)

lemma Fits.align (h : Fits X f) (e : Periods X X.gap x y) : Align f.val f.val x y :=
  e.rel (Align.refl _) (fun h k => h.trans k) (fun _ a _ b l => h _ _ (b.line a l))

def delta (X Y : Stage ι I) (x : Space ι) := Sheet.change Y.anchor X.anchor x-x

lemma delta_apply (X Y : Stage ι I) (x : Space ι) (j : ι) :
    delta X Y x j=(jump X Y x j:ℝ) := by
  rw [delta,PiLp.sub_apply,Sheet.change_coord,add_sub_cancel_left];rfl

lemma delta_zero (h : Link X Y) {j : ι} (e : j∉X.reserved) (x : Space ι) :
    delta X Y x j=0 := by rw [delta_apply,jump_zero h e,Int.cast_zero]

lemma delta_deck (X Y : Stage ι I) (x : Space ι) :
    delta X Y x∈Lattice (standard ι) := period_fiber (Sheet.preserve _ _ _)

lemma change_eq (X Y : Stage ι I) (x : Space ι) :
    Sheet.change Y.anchor X.anchor x=x+delta X Y x := (add_sub_cancel _ _).symm

lemma delta_periods (h : Link X Y)
    (k : ∀ j∈X.reserved, |x j-y j|≤ρ) :
    Periods X ρ (Sheet.change Y.anchor X.anchor x) (x+delta X Y y) := by
  constructor
  · rw [Sheet.preserve,add_comm]
    exact (project_deck ⟨_,delta_deck X Y y⟩ x).symm
  intro j e
  rw [change_eq,PiLp.add_apply,PiLp.add_apply] at e
  have a : j∈X.reserved := by
    by_contra v
    exact e (by rw [delta_zero h v,delta_zero h v])
  rw [delta_apply,delta_apply] at e
  have b : jump X Y y j≠jump X Y x j := fun v => e (by rw [v])
  exact ⟨a,(jump_cross h b (k j a)).change Y⟩

lemma Deckwise.transport {u : Space ι→Space ι} (k : Deckwise X ρ u)
    (h : Link X Y) (a : ‖x-y‖≤ρ) :
    u (Sheet.change Y.anchor X.anchor x)=u (x+delta X Y y) :=
  k.same (delta_periods h (fun i _ => by rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le (x-y) i).trans a))


end HaefligerThurston.Fourier.Vertical
