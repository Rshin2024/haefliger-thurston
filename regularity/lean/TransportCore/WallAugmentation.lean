import TransportCore.WallMix

/-! Natural operations on homogeneous tuples. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


lemma normal_induction {P : Normal X → Prop}
    (init : ∀ (x : X) (xs : List X), P (simplex (x::xs)))
    (zero : P 0) (neg : ∀ a, P a → P (-a))
    (add : ∀ a b, P a → P b → P (a+b)) (a : Normal X) : P a := by
  obtain ⟨z,rfl⟩ := representative a
  induction z using FreeAbelianGroup.induction_on with
  | zero => simpa only [map_zero] using zero
  | of l =>
    change P (simplex l)
    cases l with
    | nil => rw [simplex_nil];exact zero
    | cons x xs => exact init _ _
  | neg a ih => rw [map_neg];exact neg _ ih
  | add a b ih ik => rw [map_add];exact add _ _ ih ik

lemma gen_degree (x : X) (xs : List X) : simplex (x::xs) ∈ level X xs.length :=
  simplex_grade rfl

lemma mix_eps (f : X → Y → Z) (a : Normal X) (b : Normal Y) :
    eps _ (mix f a b) = eps _ a * eps _ b := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [mix_left_add,ih,ik,add_mul]
  | init x xs =>
    induction b using normal_induction with
    | zero => simp
    | neg _ ih => simp [ih]
    | add _ _ ih ik => simp [mix_right_add,ih,ik,mul_add]
    | init y ys =>
      have h := mix_grade f (gen_degree x xs) (gen_degree y ys)
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [mix_vertex]
        | cons y' ys => rw [level_eps h (by simp)];simp
      | cons x' xs => rw [level_eps h (by rw [List.length_cons];omega)];simp

end FiniteOrderTools.Refinement.Tuples
