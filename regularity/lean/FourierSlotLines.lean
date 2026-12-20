import FourierSlotSelection
import FourierSlotSelected
import FullSlotRepresentation
/-!
# A single rectangular seam, in both its period coordinate and the original physical coordinates
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit

open ThinArray.Internal.Comparison (Trivial)
variable [DecidableEq ι] {I : Type} {u : Direction I R} {β : ThinArray.Weight I}
   {W : ThinArray.Witness β}

variable {σ : Localize.Label ι N} {F G : I→Point n→Equiv.Perm (Space ι)}
    {W' : ThinArray.Witness β}
variable (h : σ.Protected Set.univ) (X : Raw σ W F) (Y : Raw σ W' G)


def line (σ : Localize.Label ι N) (x y : Space ι) :=
  ∃ j : Base σ, ∃ m : ℤ, y=x+edge (Base σ) j m ∧
    ∃ k : Cuts N, (j.val,k)∈σ.walls ∧
      project x∈collarAt j.val (Graph.center N k) (width N)

omit [DecidableEq ι] in
lemma included {x y : Space ι} (u : line σ x y) : seam σ.walls (Base σ) x y := by
  obtain ⟨j,m,e,o,c,r⟩ := u
  refine ⟨⟨_,to_deck (Base σ) j m⟩,e,?_,⟨(j.val,o),c,j.property⟩,r⟩
  intro i hi
  have z : i≠j.val := fun e => hi (e.symm ▸ j.property)
  simp [edge,z]

omit [DecidableEq ι] in
lemma wall_blocks {x : Space ι} (j : Base σ) {k : Cuts N}
    (c : (j.val,k)∈σ.walls) (u : project x∈collarAt j.val (Graph.center N k) (width N))
    (v : Active σ.walls (first σ) (Base σ)) (r : ℤ) :
    radius (first σ) v.val j.val ≤
      |coord (first σ) x j.val+2*r-midpoint (first σ) v.val j.val| := by
  let p : Probe σ.walls (Base σ) := ⟨(j.val,k),c,j.property⟩
  obtain ⟨a,b⟩ := bounds (first σ) v.val (p:=p) rfl
  change Graph.center N k + ((v.val p).val:ℝ)-1+width N≤
    left (first σ) v.val j.val at a
  change right (first σ) v.val j.val≤Graph.center N k+((v.val p).val:ℝ)-1+1-width N at b
  obtain ⟨s,g,q⟩ := u
  obtain ⟨l,hl⟩ := Graph.integers (x:=x j.val) g.symm
  by_contra! he
  rw [coord,midpoint,radius,abs_lt] at he
  obtain ⟨c₀,c₁⟩ := abs_le.mp q
  rcases le_or_gt ((v.val p).val:ℤ) (l+r) with t|t
  · have w : ((v.val p).val:ℝ)≤l+r := by exact_mod_cast t
    linarith
  have w : (l:ℝ)+r+1≤(v.val p).val := by exact_mod_cast t
  linarith

lemma match_step (i : I) {x y : Space ι} (u : line σ x y) :
    (frame σ x,split (Base σ) (y-x))∈tests I σ i := by
  obtain ⟨j,m,rfl,o,c,r⟩ := u
  refine ⟨j,m,fun v t => ?_,?_⟩
  · change radius _ _ _≤|(chart (first σ) (Base σ) x).2.1 j+2*1*t-midpoint _ _ _|
    rw [value,mul_one]
    exact wall_blocks j c r v t
  · dsimp only
    rw [add_sub_cancel_left,on_step,mul_one]
    congr 1;exact Subsingleton.elim _ _

omit [DecidableEq ι] in
lemma form (x y : Space ι) :
    frame σ x + split (Base σ) (y-x) = frame σ y := by
  rw [frame,←result,add_sub_cancel]

end Boxes

end HaefligerThurston.Fourier.Slot
