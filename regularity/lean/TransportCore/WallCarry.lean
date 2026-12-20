import TransportCore.WallStop

/-! Transfer an augmented contraction or a contraction of a kernel
through a retraction over a given projection. -/
noncomputable section
namespace FiniteOrderTools.Wall
open FiniteOrderTools.Refinement
variable {V U : Type} [AddCommGroup V] [AddCommGroup U]
    {c : Differential V} {b : Differential U} {n m r : ℕ} {z : V}

namespace Retreat
variable {T : Retreat c} (s : T.Stops)


variable {π : Comparison c b}

lemma projects_zero (s : T.Stops) (u : ∀ x, π.f (T.h x) = 0) (x : V) :
    π.f (homotopy s x) = 0 := by
  have q (k : ℕ) : π.f (T.walk k x) = 0 := by
    induction k with
    | zero => rw [walk_zero,map_zero]
    | succ k ih => rw [walk_succ,map_add,ih,u,add_zero]
  exact q _

lemma projects (s : T.Stops) (u : ∀ x, π.f (T.h x) = 0) (x : V) :
    π.f (retract s x) = π.f x := by
  rw [retract_value,map_sub,map_add,←π.commute,projects_zero s u,
    projects_zero s u,map_zero,zero_add,sub_zero]

def carry (s : T.Stops) (h : V →+ V) := homotopy s + h.comp (retract s)

lemma carry_apply (s : T.Stops) (h : V →+ V) (x : V) :
    carry s h x = homotopy s x + h (retract s x) := rfl

theorem carry_kernel (s : T.Stops) (u : ∀ x, π.f (T.h x) = 0)
    {h : V →+ V} (k : ∀ x ∈ T.J, π.f x = 0 → π.f (h x) = 0)
    (t : ∀ x ∈ T.J, π.f x = 0 → c.d (h x) + h (c.d x) = x)
    (e : π.f z = 0) : π.f (carry s h z) = 0 ∧
      c.d (carry s h z) + carry s h (c.d z) = z := by
  have v := (projects s u z).trans e
  constructor
  · rw [carry_apply,map_add,projects_zero s u,k _ (onto s z) v,add_zero]
  · rw [carry_apply,carry_apply,map_add,←chain,add_add_add_comm,identity,
      t _ (onto s z) v,sub_add_cancel]

theorem carry_aug (s : T.Stops) (u : ∀ x, π.f (T.h x) = 0)
    {h : V →+ V} {e : U → V}
    (t : ∀ x ∈ T.J, c.d (h x) + h (c.d x) = x - e (π.f x)) (z : V) :
    c.d (carry s h z) + carry s h (c.d z) = z - e (π.f z) := by
  rw [carry_apply,carry_apply,map_add,←chain,add_add_add_comm,identity,
    t _ (onto s z),projects s u]
  abel

end Retreat
end FiniteOrderTools.Wall
