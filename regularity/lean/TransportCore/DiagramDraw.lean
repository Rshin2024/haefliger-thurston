import TransportCore.DiagramCell

/-! Read any normalized chain of lists of parameter vertices as a
chain of restricted families. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} {π : G → A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


def draw (F : Family π X) : Normal X →+ Chains π :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift (fun v => generator (label F v))) (by
      have t : degenerateChains X ≤ (FreeAbelianGroup.lift
          (fun v => generator (label F v))).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨v,e,rfl⟩
        apply AddMonoidHom.mem_ker.mpr
        rw [word,FreeAbelianGroup.lift_apply_of]
        exact erase ⟨X,F,v,.inr e,rfl⟩
      apply (AddSubgroup.closure_le _).mpr
      rintro z (rfl|h)
      · apply AddMonoidHom.mem_ker.mpr
        rw [word,FreeAbelianGroup.lift_apply_of]
        exact erase ⟨X,F,[],.inl rfl,rfl⟩
      · exact t h)

lemma draw_list (F : Family π X) (v : List X) :
    draw F (simplex v) = generator (label F v) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma draw_pull (F : Family π Y) (f : X → Y) (z : Normal X) :
    draw (F.pull f) z = draw F (induced f z) := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init _ _ => rw [draw_list,induced_simplex,draw_list,label_map]

lemma standard_draw (F : Family π (Fin n)) :
    draw F (simplex (whole n)) = generator ⟨n,F⟩ := by rw [draw_list,standard]

lemma induction {P : Chains π → Prop}
    (init : ∀ (n : ℕ) (F : Family π (Fin n)), P (draw F (simplex (whole n))))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (neg : ∀ x, P x → P (-x)) (a : Chains π) : P a := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (null π) a
  induction a using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact zero
  | neg _ ih => rw [map_neg];exact neg _ ih
  | add _ _ ih ik => rw [map_add];exact add _ _ ih ik
  | of c =>
    change P (generator c)
    rcases c with ⟨n,F⟩
    rw [←standard_draw]
    exact init _ _

end FiniteOrderTools.Diagram
