import FourierVerticalCell
/-!
# Selected sheets including endpoints and an explicit neighborhood on the other side of the cut
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι}

open Graph FiniteSlot

def buffer (X : Stage ι I) (j : ι) (d : ℝ) :=
  {z : Space ι | z j∈Set.Icc (X.anchor j-d) (X.anchor j+1+d)}

lemma buffer_zero (X : Stage ι I) (j : ι) : buffer X j 0=stripAt X.anchor j := by
  simp [buffer,stripAt]

lemma reenter (b : Link X Y) (t : j∈Y.reserved) (k : x∈buffer Y j δ) :
    ∃ q : Space ι, q∈stripAt X.anchor j ∧ Periods X δ (Sheet.change Y.anchor X.anchor x) q := by
  let v := Sheet.index Y.anchor x j
  let z := Sheet.change Y.anchor X.anchor x
  let y := z+along j (-v)
  have a : (v:ℝ)≤z j-X.anchor j ∧ z j-X.anchor j<v+1 := by
    have e : Sheet.index X.anchor z j=v := congrFun (Sheet.keeps ..) j
    exact Int.floor_eq_iff.mp e
  refine ⟨y,?_,(along_project j (-v) z).symm,?_⟩
  · change y j∈Set.Icc (X.anchor j) (X.anchor j+1)
    unfold y
    rw [PiLp.add_apply,along_same,Int.cast_neg]
    constructor <;> linarith [a.1,a.2]
  intro i e
  have r : i=j := by
    by_contra h
    exact e (show z i=y i by unfold y;rw [PiLp.add_apply,along_ne h,add_zero])
  subst i
  refine ⟨b.reserve t,hit.change ?_ Y⟩
  apply hit.left _ b
  apply hit.first
  change x j∈Set.Icc _ _ at k
  rcases lt_or_ge (x j) (Y.anchor j) with c|c
  · exact ⟨x j,rfl,by rw [abs_le];constructor <;> linarith [k.1]⟩
  by_cases w : x j<Y.anchor j+1
  · have m : v=0 := by
      apply Int.floor_eq_iff.mpr
      rw [Int.cast_zero];constructor <;> linarith
    exact (e (show z j=y j by unfold y;rw [m,neg_zero,along_zero,add_zero])).elim
  exact ⟨_,circle_sub (x j) 1,by
    rw [Int.cast_one,abs_le];constructor <;> linarith [k.2]⟩

namespace Actor
variable (u : Actor a X Y r)

lemma probe_sheet (i : I) (s : Point r) (t : j∈Y.reserved) (k : z∈buffer Y j δ) :
    ∃ q, q∈stripAt X.anchor j ∧ Periods X (δ+(X.gap-Y.gap)) (u.probe i s z) q := by
  apply reenter u.link t
  have a := abs_le.mp (u.inverse_margin i s z _ t)
  constructor <;> linarith [k.1,k.2,a.1,a.2]

variable [Nonempty ι] {f g : FinPlot ι n}

lemma execute_observed (i : I) (hf : Fits X f) (hg : Fits X g)
    (t : j∈Y.reserved) (k : Look (stripAt X.anchor j) f g)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    Look (buffer Y j Y.gap) (u.execute i hf v w) (u.execute i hg v w) := by
  intro z e
  apply u.followed i hf hg
  intro s
  obtain ⟨q,b,h⟩ := u.probe_sheet i s t e
  rw [add_sub_cancel] at h
  exact (hf.align h).trans ((k q b).trans (hg.align h).symm)

lemma execute_strip (i : I) (hf : Fits X f) (hg : Fits X g)
    (t : j∈Y.reserved) (k : Look (stripAt X.anchor j) f g)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    Look (stripAt Y.anchor j) (u.execute i hf v w) (u.execute i hg v w) := by
  apply (u.execute_observed i hf hg t k v w).mono
  intro z e
  constructor <;> linarith [e.1,e.2,Y.gap_pos]

end Actor

end HaefligerThurston.Fourier.Vertical
