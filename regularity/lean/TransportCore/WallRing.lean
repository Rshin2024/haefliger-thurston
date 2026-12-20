import TransportCore.WallAlgebra
import TransportCore.WallComparison

/-! The shuffle chain algebra of EG is an augmented differential graded
ring over the integers. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {G : Type} [Monoid G]

lemma product_one (a : Normal G) : product a (simplex [1]) = a := by
  rw [product_right];exact (translations G).one a

lemma one_product (a : Normal G) : product (simplex [1]) a = a := by
  rw [product,single_pair,induced_comp]
  rw [show ((fun p : G × G => p.1*p.2) ∘ (fun y : G => ((1:G),y))) = id from
    funext fun x => one_mul _]
  exact induced_id _

scoped instance normalRing (G : Type) [Monoid G] : Ring (Normal G) where
  one := simplex [1]
  mul := product
  one_mul := one_product
  mul_one := product_one
  mul_assoc := product_assoc
  zero_mul x := by change product 0 x = 0; simp [product]
  mul_zero x := by change product x 0 = 0; simp [product]
  left_distrib x y z := Projector.mul_add_left y z x
  right_distrib x y z := Projector.mul_add_right x y z

def twist (X : Type) : Normal X →+ Normal X :=
  QuotientAddGroup.map _ _ (-(parity X)) (by
    have t : degenerateChains X ≤ (removed X).comap (-(parity X)) := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨l,h,rfl⟩
      change -(parity X (word l)) ∈ removed X
      rw [parity_word]
      exact AddSubgroup.neg_mem _ (sign_mem _ (removed_degenerate (degenerate_word h)))
    apply (AddSubgroup.closure_le _).mpr
    rintro w (rfl|h)
    · change -(parity X (word [])) ∈ removed X
      rw [parity_word]
      exact AddSubgroup.neg_mem _ (sign_mem _ removed_nil)
    · exact t h)

lemma twist_simplex (x : X) (xs : List X) :
    twist X (simplex (x::xs)) = sign _ xs.length (simplex (x::xs)) := by
  change q _ (-parity X (word (x::xs))) = _
  rw [parity_word,List.length_cons,sign_succ,neg_neg,sign_natural];rfl

lemma twist_grade {a : Normal X} (h : a ∈ level X n) : twist X a = sign _ n a := by
  induction h using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ ih ik => simp only [map_add,ih,ik]
  | neg _ _ ih => simp only [map_neg,ih]
  | mem _ hx =>
    obtain ⟨l,e,_,rfl⟩ := hx
    cases l with
    | nil => simp at e
    | cons x xs => rw [twist_simplex,Nat.succ.inj e]

lemma twist_mul (a b : Normal G) : twist G (a*b) = twist G a * twist G b := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [add_mul,ih,ik]
  | init x xs =>
    induction b using normal_induction with
    | zero => simp
    | neg _ ih => simp [ih]
    | add _ _ ih ik => simp [mul_add,ih,ik]
    | init y ys =>
      have t : (simplex (x::xs))*(simplex (y::ys)) ∈ level G (xs.length+ys.length) :=
        mix_grade (·*·) (gen_degree x xs) (gen_degree y ys)
      rw [twist_grade t,twist_simplex,twist_simplex,sign_add]
      exact (show product (sign _ xs.length _) (sign _ ys.length _) = _ by
        rw [mul_left_sign,mul_right_sign];rfl).symm

end FiniteOrderTools.Refinement.Tuples
