import Peak.AFlatDefs

/-! Finite analytic tests for selecting the scalar cocycles. -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology

def Asym (x y : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ y n + ε

structure Packet (d : Shape) (ι L : Type) where
  μ : L → ℕ → ℝ
  t : L → ι → ℝ
  rep : L → ι → ι
  U : Fin d.p → L → ι → Probe d
  D : Fin d.p → L → ι → ℕ → ℝ
  V : Fin d.p → Probe d

variable {d : Shape} {ι L : Type}

structure TestOK [Fintype ι] [Fintype L] (f : Fin d.p → Maps d)
    (A : ι → Maps d) (e : ι) (m C : ℝ) (P : Packet d ι L) : Prop where
  mass : ∀ᶠ n in atTop, m ≤ ∑ l, P.μ l n
  nonneg : ∀ l n, 0 ≤ P.μ l n
  bound : ∀ l, ∃ B : ℝ, ∀ n, P.μ l n ≤ B
  pos : ∀ l a, 0 < P.t l a
  le : ∀ l a, P.t l a ≤ 1
  idem : ∀ l a, P.rep l (P.rep l a) = P.rep l a
  regular : ∀ i l a, good (P.U i l a)
  witness : ∀ j, good (P.V j) ∧ err (forms (f j) - P.V j)
  first : ∀ i l a, a = e ∨ P.t l a < 1 →
    Asym (fun n => ∫ x, ‖P.U i l a n x‖) (fun n => C * P.μ l n * P.t l a)
  second : ∀ i l a, Asym (fun n => P.t l a ^ (d.p-2) * P.D i l a n)
    (fun n => C * P.μ l n)
  quadratic : ∀ i a (x : L → ℝ) n,
    test (∑ l, x l • P.U i l a) (∑ l, x l • P.U i l a) 1 n ≤
      ∑ l, x l ^ 2 * P.D i l a n
  cross : ∀ i l k a b, P.rep l a = a → P.rep k b = b → a ≠ b →
    Tendsto (test (P.U i l a) (P.U i k b) 1) atTop (𝓝 0)
  tie : ∀ i l a b, P.rep l a = P.rep l b →
    Tendsto (test (P.U i l a - P.U i l b) (P.U i l a - P.U i l b) 1) atTop (𝓝 0)
  hit : ∀ j i l, Tendsto (fun n => test (P.V j) (P.U i l e) 1 n -
    (if i = j then P.μ l n else 0)) atTop (𝓝 0)
  miss : ∀ j i l a, P.rep l a ≠ P.rep l e →
    Tendsto (test (P.V j) (P.U i l a) 1) atTop (𝓝 0)
  weak : ∀ i l a w j, lip w →
    Tendsto (fun n => ∫ x, w n x * P.U i l a n x j) atTop (𝓝 0)
  rule : ∀ i l a g, uniformD g →
    Tendsto (fun n => observe (g * A a) (P.U i l e) 1 n - observe (A a) (P.U i l e) 1 n -
      observe g (P.U i l a) 1 n) atTop (𝓝 0)

def Trial (f : Fin d.p → Maps d) : Prop :=
  ∃ m C : ℝ, 0 < m ∧ 1 ≤ C ∧
    ∀ (ι : Type) (_ : Fintype ι) (A : ι → Maps d) (e : ι), A e = 1 →
    (∀ a, uniformD (A a)) →
    ∃ (L : Type) (_ : Fintype L) (P : Packet d ι L), TestOK f A e m C P

def Experiment (f : Fin d.p → Maps d) : Prop :=
  ∀ N : ℕ → ℕ, Tendsto N atTop atTop → Trial (fun i => f i ∘ N)

end Peak
