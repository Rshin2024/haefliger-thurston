import FourierGraphExact
import GridTrees
/-!
# Simplex coordinates of every spatially varying barycentric tree
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open Diagram.Bary Diagram.Grid
open scoped Classical
abbrev Knob (ι : Type) [Fintype ι] := Weight (Ω ι)
abbrev Positions (ι : Type) [Fintype ι] (n : ℕ) := Parameter (Ω ι) (Fin (n+1))

def coeff (q : Diagram.Bary (Fin (n+1))) : Param n :=
  fun i => q.eval (fun j => if j=i then 1 else 0)

lemma coeff_mem (q : Diagram.Bary (Fin (n+1))) : coeff q∈domain n := by
  obtain ⟨m,v,t,rfl⟩ := q.by_weights
  constructor
  · intro i
    simp only [coeff,ofWeights]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (t.property.1 _) (by split <;> norm_num)
  · simp only [coeff,ofWeights]
    rw [Finset.sum_comm]
    simp [t.property.2]

def coordinates (q : Diagram.Bary (Fin (n+1))) : Point n := ⟨coeff q,coeff_mem q⟩

lemma restore (q : Diagram.Bary (Fin (n+1))) : ofWeights id (coordinates q) = q := by
  obtain ⟨m,v,t,rfl⟩ := q.by_weights
  apply Diagram.Bary.ext
  funext F
  simp only [coordinates,coeff,ofWeights,id_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

def graph (v : Fin (m+1)→Positions ι n) (t : Point m) (x : Ω ι) : Point n :=
  coordinates (Diagram.Grid.average (ofWeights v t) x)

lemma graph_eq (v : Fin (m+1)→Positions ι n) (t : Point m) (x : Ω ι) :
    (graph v t x).val = AffinePlot.mix (fun i => (coordinates (v i x)).val) t.val := by
  funext j
  rw [mix_apply,Finset.sum_apply]
  rfl

def SmoothWeight (w : Knob ι) := ContDiff ℝ ∞ (fun x : Space ι => (w (project x)).val)

def field (v : Positions ι n) := fun x => (coordinates (v (project x))).val

lemma tree_smooth {a : List (Knob ι)} (h : ∀ w∈a, SmoothWeight w)
    {v : Positions ι n} (e : v∈trees _ a) : ContDiff ℝ ∞ (field v) := by
  induction a generalizing v with
  | nil =>
    obtain ⟨i,rfl⟩ := e
    unfold field Diagram.Grid.constant;exact contDiff_const
  | cons w a ih =>
    rcases e with ⟨i,rfl⟩|⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    · unfold field Diagram.Grid.constant;exact contDiff_const
    have hw := h w (List.mem_cons_self ..)
    have hs := @ih (fun _ g => h _ (List.mem_cons_of_mem _ g))
    have q : field (blend w (x,y)) = fun z =>
        (w (project z)).val • field y z + (1-(w (project z)).val) • field x z := by
      funext z j
      exact mix_eval _ _ _ _
    rw [q]
    exact (hw.smul (hs hy)).add ((contDiff_const.sub hw).smul (hs hx))

end HaefligerThurston.Fourier.Graph
