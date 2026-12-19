import FiniteSlotUniform

/-!
# Evaluation of the inverse graph and all face identities

A default constant label makes evaluation a total function. Every use
of a target face or of support control carries the proof that the
input graph really is admissible.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Trees
open Filter Set Metric Topology Diagram Diagram.Grid
open AffinePlot (Param Point domain interpolate mix mix_apply bary corner last)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k : ℕ} {v : Fin (m+1) → Position E k} {a : List (Weight E)} {x : Plot E k}

open scoped Classical in
def evaluate (x : Plot E k) (v : Fin (m+1) → Position E k) : Plot E m :=
  if h : Applied x v then Plot.normalize _ h.choose_spec.1 else Plot.base

lemma eval_of {u : Point m → Equiv.Perm E} (h : Valid u)
    (he : ∀ t z, (u t).symm z = (x.val (parameter v t z)).symm z) :
    evaluate x v = Plot.normalize u h := by
  classical
  have hv : Applied x v := ⟨_,h,he⟩
  rw [evaluate,dite_eq_left hv]
  apply Plot.normalize_eq
  refine ⟨1,?_⟩
  intro t
  rw [mul_one]
  apply inv_injective
  exact Equiv.ext (fun z => (hv.choose_spec.2 t z).trans (he t z).symm)

lemma eval_base (v : Fin (m+1) → Position E k) : evaluate Plot.base v = Plot.base :=
  (eval_of (x:=Plot.base) (v:=v) Valid.one (fun _ _ => rfl)).trans Plot.base.normalized

lemma eval_const (x : Plot E k) (f : Fin (m+1) → Fin (k+1)) :
    evaluate x (constant E ∘ f) = x.pull (corner ∘ f) := by
  apply eval_of (x.valid.pull (corner ∘ f))
  intro t z
  rw [parameter_const]

lemma Applied.pull (h : Applied x v) (f : Fin (n+1) → Fin (m+1)) : Applied x (v ∘ f) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,hu.pull (corner ∘ f),?_⟩
  intro t z
  rw [parameter_pull]
  exact he _ _

lemma eval_pull (h : Applied x v) (f : Fin (n+1) → Fin (m+1)) :
    (evaluate x v).pull (corner ∘ f) = evaluate x (v ∘ f) := by
  obtain ⟨u,hu,he⟩ := h
  rw [eval_of hu he,Plot.pull_normalize]
  symm
  apply eval_of
  intro t z
  rw [parameter_pull]
  exact he _ _

lemma inverse_pull (x : Plot E n) (f : Fin (k+1) → Fin (n+1))
    (v : Fin (m+1) → Position E k) (t : Point m) (z : E) :
    ((x.pull (corner ∘ f)).val (parameter v t z)).symm z =
      x.val (corner (f (Fin.last k))) ((x.val (parameter (change E f ∘ v) t z)).symm z) := by
  rw [Plot.pull_apply,parameter_change]
  rfl

lemma applied_change (x : Plot E n) (f : Fin (k+1) → Fin (n+1))
    (v : Fin (m+1) → Position E k) :
    Applied (x.pull (corner ∘ f)) v ↔ Applied x (change E f ∘ v) := by
  let y := x.val (corner (f (Fin.last k)))
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨fun t => u t * y,hu.mul (x.valid.atTime _),?_⟩
    intro t z
    change y.symm ((u t).symm z) = _
    rw [he,inverse_pull]
    exact y.symm_apply_apply _
  rintro ⟨u,hu,he⟩
  refine ⟨fun t => u t * y⁻¹,hu.mul (x.valid.inv.atTime _),?_⟩
  intro t z
  change y ((u t).symm z) = _
  rw [he,inverse_pull]

lemma eval_change (x : Plot E n) (f : Fin (k+1) → Fin (n+1))
    (v : Fin (m+1) → Position E k) :
    evaluate (x.pull (corner ∘ f)) v = evaluate x (change E f ∘ v) := by
  classical
  by_cases h : Applied x (change E f ∘ v)
  · obtain ⟨u,hu,he⟩ := h
    let y := x.val (corner (f (Fin.last k)))
    have h₀ : Valid (fun t => u t * y⁻¹) := hu.mul (x.valid.inv.atTime _)
    have h₁ (t) (z) : (u t * y⁻¹).symm z =
        ((x.pull (corner ∘ f)).val (parameter v t z)).symm z := by
      change y ((u t).symm z) = _
      rw [he,inverse_pull]
    rw [eval_of hu he,eval_of h₀ h₁]
    exact Plot.normalize_eq _ _ ⟨y⁻¹,fun _ => rfl⟩
  have e := mt (applied_change x f v).mp h
  rw [evaluate,dite_eq_right e,evaluate,dite_eq_right h]

lemma Safe.pull {p : ℕ} (h : Safe a p x) (f : Fin (m+1) → Fin (k+1)) :
    Safe a p (x.pull (corner ∘ f)) := by
  intro r hr v hv
  exact (applied_change _ _ _).mpr (h _ hr _ (fun i => change_tree _ _ (hv i)))

end HaefligerThurston.FiniteSlot.Trees
