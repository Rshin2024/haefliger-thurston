import RowsKeys
import RapidOneBall

/-! From uniform per-stage hypotheses to a packed replacement trace.
All constructions here are on the original smooth maps. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Shifts
open Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {B : Book} {m : ℕ} {D : Set E} {q : Initial E m}

omit [ProperSpace E] in
def InitialRows (q : Initial E m) (v : ℕ → Word (Diff E)) :=
  (∀ ν, (v ν).length = m) ∧ (∀ ν, val (v ν) = 1) ∧
    ∀ᶠ ν in atTop, ∀ j < m, entry (v ν) j = (q.a j ν, q.b j ν)

theorem schedules {A : Row → Diff E → Prop} {u : ℕ → ℕ → Word (Diff E)}
    (good : Bounds D A) (h : InitialRows q (fun ν => u ν 0))
    (L : ∀ ν, Schedule B m (fun i => A (ν,i)) (u ν)) :
    Nonempty (Rewritten q D) := by
  let p (i : Row) := (L i.1).row i.2
  have s (i) : Safe (A (stageAt B m i)) (room B m i) (p i) := (L i.1).at_safe i.2
  have z (i) : val (p i) = 1 := ((L i.1).constant i.2).trans (h.2.1 i.1)
  have k (i) : Step B.rules (A (stageAt B m i)) (p i) (p (later i)) := (L i.1).at_step i.2
  have t (i) : (p (later i)).length ≤ room B m i := ((L i.1).after_safe i.2).1
  have p₀ (ν : ℕ) : p (ν,0) = u ν 0 := (L ν).at_zero
  have pm (ν : ℕ) : (p (ν,0)).length = m := by rw [p₀];exact h.1 ν
  obtain ⟨hx,hy,hz⟩ := good.rows (B:=B) (m:=m) s z
  obtain ⟨key,bound,r⟩ := choose_rules (B:=B) (m:=m) (p:=p) good k (fun i => (s i).1) t
  refine ⟨{
    w := tabulate p
    a := hx
    b := hy
    prefixes := hz
    pad := fun ν j hj => entry_beyond _ _ ((pm ν).trans_le hj)
    closes := fun ν => (tab_run p (ν,0) (pm ν).le).trans (z _)
    agree := ?_
    count := (extra B.rules).length
    key := key
    bound := bound
    rules := fun i hi => (r i hi).some
  }⟩
  filter_upwards [h.2.2] with ν hv j hj
  rw [tab_pair,p₀]
  exact hv j hj

omit [ProperSpace E] in
def Granted (B : Book) (A N : Diff E → Prop) (u : Word (Diff E)) :=
  ∃ M active S, Allowed B A N M active S ∧ RowIn A u ∧ Follows active 1 u

theorem regular_stages {A : Row → Diff E → Prop} {u : ℕ → ℕ → Word (Diff E)}
    (good : Bounds D A) (h : InitialRows q (fun ν => u ν 0))
    (p : ∀ ν i, Route B.rules (A (ν,i)) (span B m i) (time B m i) (u ν i) (u ν (i+1))) :
    Nonempty (Rewritten q D) := by
  apply schedules (B:=B) good h
  intro ν
  choose a b c d e using fun i => p ν i
  exact ⟨a,b,c,d,e⟩

end HaefligerThurston.Rows
