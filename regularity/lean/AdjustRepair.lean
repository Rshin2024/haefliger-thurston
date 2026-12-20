import AdjustBoundary

/-! Pointwise primitives of the coefficients at height p. All other
heights use the zero correction. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}

structure Repair (C : Localize.Control D Q) (J₀ : Q.Index → List ι)
    (k a : ℕ) (f : ℕ → ℕ) (D' : Gate ι p t) (w : Q.Index → Bundle ι) : Prop where
  low : ∀ i, Q.h i ≠ p → w i=0
  rise : ∀ i, coeff Q i ≠ 0 → Q.h i=p →
    Terms (Eligible D' (k+3) (Q.stage i) (C.label i).walls 2)
      (Triangle.tariff (f (Q.stage i+1)) a) (w i) ∧
    memberOf (J₀ i) (w i) ∧ (Sheets.W ι).d (w i)=coeff Q i

def good (C : Localize.Control D Q) (D' : Gate ι p t) (k : ℕ) (i : Q.Index)
    (d : ℕ) (x : Bundle ι) :=
  (C.label i).active ∧ Q.h i < p ∧ Eligible D' k (Q.stage i) (C.label i).walls d x

def sumWidth (f : ℕ→ℕ) (m : ℕ) := ∑ j∈Finset.range (m+2), f j
def itemCost (p a F H : ℕ) := F + H * (Triangle.tariff F a * 2^(p+2))
def cost (p a : ℕ) (c f : ℕ→ℕ) (m : ℕ) :=
  f (m+1) * itemCost p a (sumWidth f m) (c m)

lemma price_le (h : n ≤ m) (f : ℕ→ℕ) : f (n+1) ≤ sumWidth f m :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

lemma tariff_mono (a : ℕ) (h : m ≤ n) : Triangle.tariff m a ≤ Triangle.tariff n a :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) (Nat.mul_le_mul_right _ h)

lemma member_mono (g : memberOf l y) {u : List ι} (s : u ⊆ l) :
    y ∈ kernelAt u := weak g s

def kernels (J₀ : Q.Index → List ι) := entries (fun i => kernelAt (J₀ i))

theorem contribution (u : Before C J₀ k b f) (i : Q.Index)
    (e : memberOf (J₀ i) y) :
    (Sheets.W ι).attach (Q.X.row i) y ∈ kernels (Q:=Q) J₀ := by
  intro j
  rw [Left.attach_apply]
  by_cases w : j∈(Q.X.row i).support
  · exact member_act (member_mono e (u.restrict i j w)) _
  rw [notMem_support_iff.mp w,map_zero,AddMonoidHom.zero_apply]
  exact AddSubgroup.zero_mem _

end HaefligerThurston.Sheets.Adjust
