import FourierVerticalRaw
/-!
# The exact closed collars underlying the rectangular periodicity tests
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
namespace Stage
variable (X : Stage ι I)

lemma occupied : ∃ x, Deep X 0 x := by
  obtain ⟨z,h⟩ := Slot.Boxes.occupied X.tag
  exact ⟨z,Deep.room_iff.mp (Slot.Boxes.covers (Color.primary X.tag) h)⟩

lemma rolled {j : ι} (h : ¬hit X j X.gap z) (a : j∈X.reserved) :
    ∃ c : Key X.tag, ∃ m : ℤ,
      |coord X.anchor z j+2*m-Slot.Boxes.midpoint X.anchor c.val j| <
        radius X.anchor c.val j := by
  obtain ⟨x,hx⟩ := X.occupied
  let m := ⌊z j-X.anchor j⌋
  let y := WithLp.toLp 2 (Function.update x.ofLp j (z j-m))
  have e : y j=z j-m := by simp [y]
  have v (i) (t : i≠j) : y i=x i := by simp [y,t]
  have u : Deep X 0 y := by
    constructor
    · intro i k
      by_cases t : i=j
      · subst i
        rw [Sheet.index,e,sub_right_comm,Int.floor_sub_intCast]
        exact sub_self _
      rw [Sheet.index,v i t];exact hx.index i k
    intro i k b
    by_cases t : i=j
    · subst i
      rw [add_zero] at b
      exact h (b.of_eq (by rw [e,circle_sub]))
    exact hx.away i k (b.of_eq (by rw [v i t]))
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (Deep.room_iff.mpr u)
  refine ⟨c,-m,?_⟩
  have q := (open_iff X.anchor c.val y j).mpr (slot_le
    (show y∈cell X.anchor X.gap c.val from hc) a)
  rw [coord,e] at q
  rw [coord,Int.cast_neg,show 2*(z j-X.anchor j)-1+2*(-(m:ℝ))=
    2*(z j-m-X.anchor j)-1 by ring]
  exact q

lemma test [DecidableEq ι] {i : I} {x v : Ports X.tag} (e : (x,v)∈Slot.Boxes.tests I X.tag i) :
    ∃ j : X.reserved, ∃ m : ℤ, v=split X.reserved (along j.val m) ∧
      hit X j.val X.gap ((frame X.tag).symm x) := by
  obtain ⟨j,m,hc,hv⟩ := e
  refine ⟨j,m,?_,?_⟩
  · change v=split X.reserved (edge X.reserved j m)
    rw [on_step]
    simp only [mul_one] at hv
    rw [hv]
    congr 1;exact Subsingleton.elim _ _
  by_contra t
  obtain ⟨c,l,u⟩ := X.rolled t j.property
  have v := hc c l
  rw [←Slot.Boxes.value _ _ _ j,←show frame X.tag=Slot.Boxes.chart X.anchor X.reserved from rfl,
    Equiv.apply_symm_apply] at u
  apply u.not_ge
  simpa only [mul_one,Slot.Boxes.pieces,data] using! v

end Stage

end HaefligerThurston.Fourier.Vertical
