import FourierSlotPhysical
import FiniteSlotRooms
/-!
# A finite collection of open convex boxes for each actual reserved-wall configuration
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


abbrev Probe (M : Localize.Markers ι N) (R : Set ι) :=
  {p : ι × Cuts N // p∈M ∧ p.1∈R}

abbrev Code (M : Localize.Markers ι N) (R : Set ι) := Probe M R→Fin 3

def bottom (b : Code M R) (p : Probe M R) :=
  Graph.center N p.val.2 + ((b p).val:ℝ)-1

def cell (a : ι→ℝ) (δ : ℝ) (b : Code M R) :=
  {z : Space ι | (∀ i∈R, z i∈Set.Ioo (a i+δ) (a i+1-δ)) ∧
    ∀ p : Probe M R, z p.val.1∈Set.Ioo (bottom b p+δ) (bottom b p+1-δ)}

lemma opened (a : ι→ℝ) (δ : ℝ) (b : Code M R) : IsOpen (cell a δ b) := by
  simp only [cell,Set.ofPred_and,Set.ofPred_forall]
  exact (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite
    (fun _ => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous))).inter
    (isOpen_iInter_of_finite (fun p => isOpen_Ioo.preimage (EuclideanSpace.proj p.val.1).continuous))

omit [Fintype ι] in
lemma project_convex (i : ι) (a b : ℝ) :
    Convex ℝ {z : Space ι | z i∈Set.Ioo a b} := by
  intro x hx y hy u v h₁ h₂ h₃
  exact convex_Ioo a b hx hy h₁ h₂ h₃

omit [Fintype ι] in
lemma convex (a : ι→ℝ) (δ : ℝ) (b : Code M R) : Convex ℝ (cell a δ b) := by
  simp only [cell,Set.ofPred_and,Set.ofPred_forall]
  exact (convex_iInter fun i => convex_iInter fun _ => project_convex i _ _).inter
    (convex_iInter fun p => project_convex p.val.1 _ _)

omit [Fintype ι] in
lemma index (h : 0≤δ) {b : Code M R} (e : z∈cell a δ b) (p : Probe M R) :
    ⌊z p.val.1-Graph.center N p.val.2⌋ = ((b p).val:ℤ)-1 := by
  have u := e.2 p
  rw [Set.mem_Ioo,bottom] at u
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

omit [Fintype ι] in
lemma separate (h : 0≤δ) {b c : Code M R} (e : b≠c) : Disjoint (cell a δ b) (cell a δ c) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply e
  funext p
  apply Fin.ext
  exact_mod_cast (sub_left_inj.mp ((index h hx p).symm.trans (index h hy p)))

end Boxes

end HaefligerThurston.Fourier.Slot
