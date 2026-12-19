import FourierVerticalInterior
/-!
# A sheet change is one fixed passive translation on each occupied source chamber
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

open Graph

lemma delta_bound (X Y : Stage ι I) (x : Space ι) : ‖delta X Y x‖ ≤ Fintype.card ι := by
  apply le_trans _ (mul_one _).le
  apply Evaluation.vector_norm
  intro j
  rw [Real.norm_eq_abs,delta,PiLp.sub_apply]
  exact Sheet.short (Color.primary Y.tag _) (Color.primary X.tag _)

namespace Link
variable (h : Link X Y)

include h in
lemma orthogonal (x : Space ι) {i : I} {v : Space ι} (e : v∈X.axes i) :
    ⟪v,delta Y X x⟫=0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases t : j∈X.reserved
  · rw [X.passive _ _ e j t,inner_zero_left]
  · rw [delta,PiLp.sub_apply,Sheet.unchanged (h.fixed j t).symm,sub_self,inner_zero_right]

include h in
lemma constant {c : Key X.tag} (e : x∈X.room.cell c) (b : y∈X.room.cell c) :
    delta Y X x=delta Y X y := by
  have u := Deep.room_iff.mp (X.room.into c e)
  have v := Deep.room_iff.mp (X.room.into c b)
  ext j
  by_cases t : j∈X.reserved
  · obtain ⟨l,a,d⟩ := h.keep j _ (Y.covers j trivial)
    let p : Probe X.tag.walls X.reserved := ⟨(j,l),a,t⟩
    have m : Sheet.index Y.anchor x j=Sheet.index Y.anchor y j := by
      change ⌊x j-Graph.center Y.N (Y.tag.first j)⌋=⌊y j-Graph.center Y.N (Y.tag.first j)⌋
      rw [←d]
      exact (Slot.Boxes.index (width_pos _).le (b:=c.val) (a:=X.anchor) e p).trans
        (Slot.Boxes.index (width_pos _).le (b:=c.val) (a:=X.anchor) b p).symm
    rw [delta_apply,delta_apply,jump,jump,u.index _ t,v.index _ t,m]
  · rw [delta,delta,PiLp.sub_apply,PiLp.sub_apply,Sheet.unchanged (h.fixed j t).symm,
      Sheet.unchanged (h.fixed j t).symm,sub_self,sub_self]

def translation (_h : Link X Y) (c : Key X.tag) : Space ι := delta Y X c.property.choose

lemma translation_eq {c : Key X.tag} (e : x∈X.room.cell c) :
    Sheet.change X.anchor Y.anchor x=x+h.translation c := by
  rw [change_eq,translation,h.constant e c.property.choose_spec]

lemma translation_lattice (c : Key X.tag) : h.translation c∈Lattice (standard ι) :=
  delta_deck _ _ _

lemma translation_size (c : Key X.tag) : ‖h.translation c‖≤Fintype.card ι :=
  delta_bound _ _ _

lemma translation_perp (c : Key X.tag) {i : I} {v : Space ι} (e : v∈X.axes i) :
    ⟪v,h.translation c⟫=0 := h.orthogonal _ e

include h in
lemma continuous : ContinuousOn (Sheet.change X.anchor Y.anchor) X.room.total := by
  intro x a
  obtain ⟨c,e⟩ := Set.mem_iUnion.mp a
  have b : ContinuousAt (fun z : Space ι => z+h.translation c) x :=
    (continuous_id.add continuous_const).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply b.congr
  filter_upwards [(X.room.opened c).mem_nhds e] with z k
  exact (h.translation_eq k).symm

end Link

end HaefligerThurston.Fourier.Vertical
