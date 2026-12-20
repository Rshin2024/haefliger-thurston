import ChainShuffles
import FourierGraphSpacing

/-! A single family of derivative bounds closed under all operations
up to the prescribed height and all of the finitely many coordinates. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {p t j q : ℕ}
open scoped BigOperators

def bound (f : I → ℕ → ℝ) [Fintype I] (r : ℕ) := ∑ i, |f i r|

lemma below (f : I → ℕ → ℝ) [Fintype I] (i : I) : f i ≤ bound f := fun r =>
  (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (f j r)) (Finset.mem_univ i))

lemma bound_pos (f : I → ℕ → ℝ) [Fintype I] (r : ℕ) : 0 ≤ bound f r :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

def graphCost (p : ℕ) (i : ι) (n m : ℕ) :=
  Graph.price ((spaced p).valid i) n m

def original (ι : Type) [Fintype ι] (R : Gauge.Rates) (p : ℕ) :=
  bound fun i : Fin (p+3) => Gauge.normCost ι R i.val

def faceBound (A : ℕ→ℝ) (p : ℕ) :=
  bound fun i : Fin (p+3) => faceCost A i.val

def actorBound (ι : Type) [Fintype ι] (R : Gauge.Rates) (A : ℕ→ℝ) (p : ℕ) :=
  bound fun i : Fin (p+3) => actionCost ι R (faceCost A i.val) i.val

def gridBound (ι : Type) [Fintype ι] (A : ℕ→ℝ) (p : ℕ) :=
  bound fun i : ι × Fin (p+3) × Fin (p+3) => Graph.output A
    (graphCost p i.1 i.2.1.val i.2.2.val)

def increase (ι : Type) [Fintype ι] (R : Gauge.Rates) (p : ℕ) (A : ℕ→ℝ) :=
  (A ⊔ faceBound A p) ⊔ (actorBound ι R A p ⊔ gridBound ι A p)

def envelope (ι : Type) [Fintype ι] (R : Gauge.Rates) (p : ℕ) : ℕ → ℕ → ℝ
  | 0 => original ι R p
  | k+1 => increase ι R p (envelope ι R p k)

lemma starts (a : m ≤ p+2) : Gauge.normCost ι R m ≤ envelope ι R p 0 :=
  below (fun i : Fin (p+3) => Gauge.normCost ι R i.val) (⟨m,Nat.lt_succ_of_le a⟩ : Fin (p+3))

lemma advance : envelope ι R p k ≤ envelope ι R p (k+1) :=
  le_sup_left.trans le_sup_left

lemma envelope_mono (a : k≤j) : envelope ι R p k ≤ envelope ι R p j :=
  (show Monotone (envelope ι R p) from monotone_nat_of_le_succ (fun _ => advance)) a

lemma positive (ι : Type) [Fintype ι] (R : Gauge.Rates) (p k r : ℕ) :
    0 ≤ envelope ι R p k r :=
  (bound_pos (fun i : Fin (p+3) => Gauge.normCost ι R i.val) r).trans (envelope_mono (ι:=ι) (R:=R) (p:=p) (Nat.zero_le k) r)

lemma faces (a : m ≤ p+2) : faceCost (envelope ι R p k) m ≤ envelope ι R p (k+1) :=
  (below (fun i : Fin (p+3) => faceCost (envelope ι R p k) i.val) (⟨m,Nat.lt_succ_of_le a⟩ : Fin (p+3))).trans (le_sup_right.trans le_sup_left)

lemma acts (a : m ≤ p+2) : actionCost ι R (faceCost (envelope ι R p k) m) m ≤ envelope ι R p (k+1) :=
  (below (fun i : Fin (p+3) => actionCost ι R (faceCost (envelope ι R p k) i.val) i.val) (⟨m,Nat.lt_succ_of_le a⟩ : Fin (p+3))).trans (le_sup_left.trans le_sup_right)

lemma grids (i : ι) (a : n ≤ p+2) (b : m ≤ p+2) :
    Graph.output (envelope ι R p k) (graphCost p i n m) ≤ envelope ι R p (k+1) :=
  (below (fun a : ι × Fin (p+3) × Fin (p+3) => Graph.output (envelope ι R p k) (graphCost p a.1 a.2.1.val a.2.2.val)) ((i,⟨n,Nat.lt_succ_of_le a⟩,⟨m,Nat.lt_succ_of_le b⟩) :
    ι × Fin (p+3) × Fin (p+3))).trans (le_sup_right.trans le_sup_right)

end HaefligerThurston.Localize
