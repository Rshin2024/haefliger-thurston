import FiniteSlotGrid
import FiniteSlotSubdivision

/-!
# A common subdivision depth for all summands of a finite chain

Both the input chain and the identities used to express equality in a
free quotient can be subdivided with this same depth.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear Placement.Linear.Model
open Refinement Refinement.Tuples Diagram Diagram.Grid Filter Topology
open AffinePlot.Stairs (Narrow diameter standard_mesh vector_of_length)
open AffinePlot (Point)

variable {m n k j : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def span (M : Model) (n : ℕ) (P : M.obj n → Prop) :=
  AddSubgroup.closure {z | ∃ x, P x ∧ z = gen x}

lemma span_gen {P : M.obj n → Prop} {x : M.obj n} (hx : P x) : gen x ∈ span M n P :=
  AddSubgroup.subset_closure ⟨x,hx,rfl⟩

lemma span_le (P : M.obj n → Prop) : span M n P ≤ M.block n := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨_,_,rfl⟩
  exact gen_mem _

lemma eventual_map {V W X : Type} [AddCommGroup V] [AddCommGroup W]
    {S : Set V} {T : AddSubgroup W} {z : V} (hz : z ∈ AddSubgroup.closure S)
    {l : Filter X} (f : X → V →+ W) (h : ∀ x ∈ S, ∀ᶠ i in l, f i x ∈ T) :
    ∀ᶠ i in l, f i z ∈ T := by
  induction hz using AddSubgroup.closure_induction with
  | zero => exact Eventually.of_forall (fun _ => by rw [map_zero];exact T.zero_mem)
  | mem _ e => exact h _ e
  | neg _ _ ih =>
    filter_upwards [ih] with i hi
    rw [map_neg]
    exact T.neg_mem hi
  | add _ _ _ _ ih ik =>
    filter_upwards [ih,ik] with i hi hk
    rw [map_add]
    exact T.add_mem hi hk

namespace Trees

variable (A : Action M) {a : List (Weight E)}

def combined (A : Action M) : Action (slots E M) := (slotAction E).product A

def ready (a : List (Weight E)) (M : Model) (n p : ℕ) :=
  span (slots E M) n (fun x => Safe a p x.1)

lemma close_mesh {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ v : Fin (n+1) → Point n, Narrow n ((1/2:ℝ)^k) (List.ofFn v) →
      Graph.Close v δ := by
  have h : Tendsto (fun k : ℕ => (n:ℝ) * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).const_mul (n:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds hd)] with k hk
  intro v hv i j
  have e := diameter hv.2 (by positivity) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  rw [List.length_ofFn,Nat.add_sub_cancel] at e
  exact e.trans_lt hk

variable [FiniteDimensional ℝ E]

lemma eventually_safe (x : Plot E n) (h : ∀ w ∈ a, Good w) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ v : Fin (n+1) → Point n, Narrow n ((1/2:ℝ)^k) (List.ofFn v) →
      Safe a p (x.pull v) := by
  obtain ⟨δ,hd,hu⟩ := uniform x h n p
  filter_upwards [close_mesh hd n] with k hk
  exact fun v hv => hu v (hk _ hv)

theorem eventually_ready (h : ∀ w ∈ a, Good w) {z : (slots E M).A}
    (hz : z ∈ (slots E M).block n) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, (combined A).subdivision k z ∈ ready a M n p := by
  apply eventual_map hz
  rintro _ ⟨x,rfl⟩
  filter_upwards [eventually_safe x.1 h p] with k hk
  rw [Action.subdivision_gen]
  apply map_words _ (collect (standard_mesh n k))
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [Action.render_vector]
  exact span_gen (M:=slots E M) (n:=n) (P:=fun y => Safe a p y.1) (x:=(combined A).sample x v)
    (hk _ hl)

end Trees
end HaefligerThurston.FiniteSlot
