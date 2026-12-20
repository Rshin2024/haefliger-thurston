import RapidLayout
import Mathlib.Data.Nat.Pairing

/-! Polynomially controlled enumeration of all slots. This gives
a direct way to use a recipe for sequences on an entire grid. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric Real

def index (z : Cell) := Nat.pair z.1 (Nat.pair z.2.1 z.2.2)
def cell (i : ℕ) : Cell := ((Nat.unpair i).1,Nat.unpair (Nat.unpair i).2)

@[simp] lemma cell_index (z : Cell) : cell (index z) = z := by
  simp [cell,index,Nat.unpair_pair]

@[simp] lemma index_cell (i : ℕ) : index (cell i) = i := by
  simp [cell,index,Nat.pair_unpair]

lemma number_index (z : Cell) : number z ≤ index z := by
  exact (show number z ≤ z.1 + Nat.pair z.2.1 z.2.2 by
    unfold number;rw [Nat.add_assoc];exact Nat.add_le_add_left (Nat.add_le_pair _ _) _).trans (Nat.add_le_pair ..)

lemma wt_pair {i j k : ℕ} (h : i ≤ k) (l : j ≤ k) :
    wt (Nat.pair i j) ≤ 2 * wt k := by
  have a : Nat.pair i j + 1 ≤ (k+1)^2 :=
    (Nat.pair_lt_max_add_one_sq i j).trans_le (by gcongr;exact max_le h l)
  have b : (Nat.pair i j:ℝ) + 1 ≤ ((k:ℝ)+1)^2 := by exact_mod_cast a
  have r := log_le_log (by positivity) b
  rw [log_pow,Nat.cast_ofNat] at r
  exact r

lemma index_bound (z : Cell) : wt (index z) ≤ 4 * clock z := by
  let k := number z
  let t := Nat.pair z.2.1 z.2.2
  have a : wt t ≤ 2 * wt k := wt_pair (by unfold k number;omega) (by unfold k number;omega)
  have b : wt z.1 ≤ 2 * wt k := by
    have p : wt z.1 ≤ wt k := outer z
    linarith [wt_nn k]
  have c := wt_pair (le_max_left z.1 t) (le_max_right _ _)
  have e : wt (max z.1 t) ≤ 2 * wt k := by
    rw [wt_mono.map_max]
    exact max_le b a
  change wt (Nat.pair z.1 t) ≤ 4 * wt k
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Decays.enum {x : Cell → Diff E} (h : Decays clock x) : Decays wt (x ∘ cell) := by
  intro n
  obtain ⟨a,ha,hx⟩ := h n
  refine ⟨a ∘ cell,?_,fun i => hx _⟩
  intro M hm
  obtain ⟨c,hc,g⟩ := ha (4*M) (by positivity)
  refine ⟨c,hc,fun i => (g (cell i)).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  apply exp_le_exp.mpr
  have v := index_bound (cell i)
  rw [index_cell] at v
  linarith [mul_le_mul_of_nonneg_left v hm.le]

lemma Both.enum {x : Cell → Diff E} (h : Both clock x) : Both wt (x ∘ cell) :=
  ⟨h.1.enum,h.2.enum⟩

lemma Both.decode {x : ℕ → Diff E} (h : Both wt x) : Both clock (x ∘ index) :=
  h.along index fun i => wt_mono (number_index i)

lemma series_grid {r : ℝ} {x : Grid (Diff E)}
    (h : x ∈ arrays (closedBall (0:E) r)) : Sequences (entries x ∘ cell) :=
  ⟨(arrays_iff.mp h).1.enum,r,fun i => ((arrays_iff.mp h).2 (cell i)).inside⟩

lemma of_series_grid {x : Grid (Diff E)} (h : Sequences (entries x ∘ cell)) :
    Both clock (entries x) := by
  have eq : (entries x ∘ cell) ∘ index = entries x := by funext;simp
  exact eq ▸ h.1.decode

lemma global_tail {P : Cell → Prop} (h : ∀ᶠ i in atTop, P (cell i)) :
    ∃ N, ∀ ν ≥ N, ∀ r j, P (ν,r,j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨N,fun ν hν r j => ?_⟩
  let z : Cell := (ν,r,j)
  have hn : N ≤ index z := hν.trans ((show ν ≤ number z by simp [number,z];omega).trans
    (number_index z))
  simpa only [cell_index] using hN _ hn

end HaefligerThurston.Rapid
