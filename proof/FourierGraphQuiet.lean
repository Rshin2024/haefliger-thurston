import FourierGraphMarks
/-!
# Exact exterior marks on an unused collar of the mesh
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
variable {a : List (Knob ι)} {v : Fin (m+1) → Positions ι n}

variable {E V : Set (Ω ι)} {F H : Model ι X} {w : Fin (m+1)→Parameter (Ω ι) X}

def Fixed (E : Set (Ω ι)) (p : X→Actual ι) :=
  ∀ x∈E, ∀ s t, travel p s t x=x

lemma Fixed.same {p q : X→Actual ι} (h : Fixed E p) (g : Fixed E q) : Same E p q :=
  fun _ e _ _ => (h _ e _ _).trans (g _ e _ _).symm

lemma Same.union {p q : X→Actual ι} (a : Same E p q) (b : Same V p q) :
    Same (E∪V) p q := fun x h => h.elim (a x) (b x)

lemma Applied.quiet (u : Applied d C F w) (h : ∀ x∈E, ∀ i j, w i x=w j x) :
    Fixed E (sample ((evaluation ι).substitute F) w) := by
  intro x hx s t
  let p := sample ((evaluation ι).substitute F) w
  have h₀ (z : Point m) : ((p z)⁻¹).val x = ((p (corner 0))⁻¹).val x :=
    ((p z).val.eq_symm_apply.mpr (u.fixed (h x hx) z)).symm
  exact (inverse_travel _ _ _ _ _).mpr ((h₀ t).trans (h₀ s).symm)

lemma Applied.exact_on {f : Fin (n+1)→X}
    (u : Applied d C F (remap f v)) (t : Point m) :
    Fits (fun x => sample F f (graph v t x))
      (sample ((evaluation ι).substitute F) (remap f v) t) := by
  have h := u.exact t
  simp_rw [graph_average] at h
  exact h

theorem preserve {f : Fin (n+1)→X}
    (u : Applied d A F (remap f v)) (z : Applied d B H (remap f v))
    (h : Same E (sample F f) (sample H f)) (b : ∀ x∈V, ∀ i j, v i x=v j x) :
    Same (E∪V) (sample ((evaluation ι).substitute F) (remap f v))
      (sample ((evaluation ι).substitute H) (remap f v)) := by
  have hm : ∀ x∈V, ∀ i j, remap f v i x=remap f v j x :=
    fun _ e _ _ => congrArg (Diagram.Bary.map f) (b _ e _ _)
  exact (h.destination (graph v) u.exact_on z.exact_on).union ((u.quiet hm).same (z.quiet hm))

omit [Fintype ι] in
lemma quiet_fin {B : Type} (s : Selectors (Ω ι) B) (i : B)
    (h : s.quiet i (List.ofFn w)) :
    ∀ x∈s.region i, ∀ a b, w a x=w b x :=
  fun _ e a b => h _ (List.mem_ofFn.mpr ⟨a,rfl⟩) _ (List.mem_ofFn.mpr ⟨b,rfl⟩) _ e

lemma valid_fin (h : valid a (m+1) (List.ofFn v)) : ∀ i, v i∈trees _ a :=
  fun i => h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

end HaefligerThurston.Fourier.Graph
