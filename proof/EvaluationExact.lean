import EvaluationPlan
/-!
# Exact evaluated defect and a uniform family of mixed commutators

One slot of every pair is small to order N. All conjugating elements
belong to the same controlled group. The estimates have the same fixed
loss for both slots of every commutator in the finite replacement.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Summation Hopf
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ}

abbrev Bank (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ) (N : ℕ) :=
  GroupAt ι (Two ι) t N

namespace Bank

def part (w : Word (Bank ι t N)) (j : Fin w.length × Bool) : Bank ι t N :=
  if j.2 then (w.get j.1).2 else (w.get j.1).1

open Classical in
def order (g : Bank ι t N) : ℕ := if Silent g then N else 1

lemma order_silent {g : Bank ι t N} (hg : Silent g) : order g = N := by
  simp [order,hg]

lemma order_error (he : t ≤ 1) (g : Bank ι t N) :
    Error (order g) (actual g.val) (fixed ι (Two ι)) := by
  unfold order
  split
  · exact Silent.low he (by assumption)
  · exact g.high he

def Precision (w : Word (Bank ι t N)) :=
  (∀ i : Fin w.length,
    order (part w (i,false)) = N ∨ order (part w (i,true)) = N) ∧
  ∃ L A : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, ∃ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Bool → Evaluation.Input ι) (u β : Width.Param),
      u.val * β.val⁻¹^A ≤ δ → (∀ b, Size L (u.val^4) (g b)) →
      (∀ M : ℝ, 0 ≤ M → (∀ b, Size (r+L) M (g b)) →
        ∀ j, Difference ((part w j).val (sample g u β)) id r
          (u.val^(order (part w j)) * (C * β.val⁻¹^a * (1+(u.val^4)⁻¹*M)))) ∧
      ((∀ b, Size (r+L) (u.val^4) (g b)) →
        ∀ j, Difference ((part w j).val (sample g u β)) id r
          (u.val^(order (part w j)) * (C * β.val⁻¹^a)))

lemma mixed_precision (he : t ≤ 1) (w : Word (Bank ι t N))
    (h : ∀ e ∈ w, Silent e.1 ∨ Silent e.2) : Precision w := by
  constructor
  · intro i
    exact (h _ (List.get_mem w i)).imp order_silent order_silent
  · exact actual_estimates (k:=fun j => order (part w j))
      (G:=fun j => actual (part w j).val) (F:=fun _ => fixed ι (Two ι))
      (fun j => order_error he (part w j))

end Bank

namespace Slots.Template
variable {hs : 0 < s₀} {h : s₀ < s} {k : s < t} {hN : 4 < N}
  (T : Template ι hs h k hN) (he : t ≤ 1)

def mixedWord : Word (Bank ι t N) :=
  T.defect he (firstArg ι) (nextArg ι) (pair_inside ι false)

def S (g : Evaluation.Input ι) (u β : Width.Param) :=
  standalone (k.le.trans he) (freeVal T.u) g u β

theorem exact_at (g : Bool → Evaluation.Input ι) (u β : Width.Param) :
    (val (T.mixedWord he)).val (sample g u β) =
      T.S he (g false) u β * T.S he (g true) u β * (T.S he ((g false).comp (g true)) u β)⁻¹ := by
  rw [mixedWord,T.identity,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
    Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,T.target_val,T.target_val,T.target_val]
  rw [unary_product]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (unary_input _ _ g u β false) (unary_input _ _ g u β true)) rfl

theorem exact_mixed :
    (T.mixedWord he).length = 6*T.u.length + T.v.length ∧
    Bank.Precision (T.mixedWord he) ∧
    ∀ (g : Bool → Evaluation.Input ι) (u β : Width.Param),
      (val (T.mixedWord he)).val (sample g u β) =
        T.S he (g false) u β * T.S he (g true) u β * (T.S he ((g false).comp (g true)) u β)⁻¹ :=
  ⟨T.length he _ _ _, Bank.mixed_precision he _ (T.mixed he _ _ (pair_inside ι false)
    (pair_inside ι true)), T.exact_at he⟩

end Slots.Template
end HaefligerThurston.Evaluation
