import RowRateHeight
import RowRateRoute

/-!
# Scalar induction for a sequence of granted principal rows

For each stage the admissible auxiliary set and the target word
predicate may depend on the actual source row. All finite exceptional
steps are retained. At any given high order the recurrence needs only
hold outside a finite set of stages and initial indices.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}

open HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Factor.Coordinates MeasureTheory
open HaefligerThurston.Rows

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)}
  {m : ℕ} {q : Rapid.Initial (Space I) m}
  {D : Set (Space I)} {B : Book} {v : ℕ → Word (Diff (Space I))}

structure Iteration (μ : Measure (Space I)) (q : Rapid.Initial (Space I) m)
    (D : Set (Space I)) (B : Book) (u : ℕ → ℝ) (v : ℕ → Word (Diff (Space I))) where
  P : ℕ
  floor : ℕ
  valid : Seed u
  finite : B.FiniteVars
  initial : InitialRows q v
  bounded : ∀ r : ℕ, ∃ K : ℝ, ∀ ν, height μ r (v ν) ≤ K
  good : Row → Word (Diff (Space I)) → Prop
  start : ∀ ν, good (ν,0) (v ν)
  aux : Row → Word (Diff (Space I)) → Diff (Space I) → Prop
  target : Row → Word (Diff (Space I)) → Diff (Space I) → Prop
  grants : ∀ z l, good z l → l.length = Rows.length B m z.2 → val l = 1 →
    Granted B (aux z l) (target z l) l
  advances : ∀ z l, good z l → ∀ w, RowIn (target z l) w →
    w.length = Rows.length B m (z.2+1) → val w = 1 → good (z.1,z.2+1) w
  inside : ∀ z l, good z l → ∀ g, aux z l g → Fixes D g
  growth : ∀ r ≥ floor, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z in cofinite, ∀ l, good z l →
    ∀ w, RowIn (target z l) w → height μ r w ≤
      C^(z.2+1) * (sigma u z)⁻¹^P * height μ r l
  decay : ∀ n, ∃ r ≥ floor, ∀ᶠ z in cofinite, ∀ l, good z l →
    height μ r l ≤ (sigma u z)⁻¹^(P+3) →
    ∀ g, aux z l g → Rapid.gauge g n ≤ sigma u z

namespace Iteration
variable (d : Iteration μ q D B u v)

def RowAt (ν i : ℕ) :=
  {l : Word (Diff (Space I)) // d.good (ν,i) l ∧ l.length = Rows.length B m i ∧ val l = 1}

def begin (ν : ℕ) : d.RowAt ν 0 :=
  ⟨v ν,d.start ν,d.initial.1 ν,d.initial.2.1 ν⟩

lemma advance (ν i : ℕ) (l : d.RowAt ν i) :
    ∃ w : d.RowAt ν (i+1), RowIn (d.target (ν,i) l.val) w.val ∧
      Route B.rules (d.aux (ν,i) l.val) (span B m i) (time B m i) l.val w.val := by
  obtain ⟨a,b,c⟩ := l.property
  obtain ⟨M,X,S,e,f,h⟩ := d.grants (ν,i) l.val a b c
  obtain ⟨w,hw,hv,hy,route⟩ := e.stage f h c
  rw [b] at hw route
  exact ⟨⟨w,d.advances _ _ a _ hy hw hv,hw,hv⟩,hy,route⟩

def row (ν : ℕ) : ∀ i, d.RowAt ν i
  | 0 => d.begin ν
  | i+1 => (d.advance ν i (row ν i)).choose

def Y (r : ℕ) (z : Row) := height μ r (d.row z.1 z.2).val

lemma adjacent (z : Row) : RowIn (d.target z (d.row z.1 z.2).val) (d.row z.1 (z.2+1)).val :=
  (d.advance z.1 z.2 (d.row z.1 z.2)).choose_spec.1

lemma high (r : ℕ) (hr : d.floor ≤ r) :
    ∀ᶠ z in cofinite, d.Y r z ≤ (sigma u z)⁻¹^(d.P+3) := by
  obtain ⟨C,hC,e⟩ := d.growth r hr
  apply d.valid.growth d.P hC (fun _ => (height_pos ..).le) (d.bounded r)
  filter_upwards [e] with z hz
  exact hz _ (d.row _ _).property.1 _ (d.adjacent z)

lemma jets (n : ℕ) :
    ∀ᶠ z in cofinite, ∀ g, d.aux z (d.row z.1 z.2).val g → Rapid.gauge g n ≤ sigma u z := by
  obtain ⟨r,hr,e⟩ := d.decay n
  filter_upwards [e,d.high r hr] with z hz he
  exact hz _ (d.row _ _).property.1 he

include d in
theorem written : Nonempty (Rewritten q D) :=
  realize_of_seed (w:=fun ν i => (d.row ν i).val)
    (V:=fun z => d.aux z (d.row z.1 z.2).val)
    d.valid d.finite d.initial
    (fun ν i => (d.advance ν i (d.row ν i)).choose_spec.2)
    (fun z => d.inside z _ (d.row _ _).property.1) d.jets

end Iteration
end HaefligerThurston.RowRate
