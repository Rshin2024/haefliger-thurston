import TransportCore.WallRing

/-! The actual DGA of normalized chains of the simplicial group EG. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {G : Type} [Monoid G]

lemma twist_twice (a : Normal X) : twist X (twist X a) = a := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init p ps => rw [twist_simplex,sign_natural,twist_simplex,sign_twice]

lemma twist_boundary (a : Normal X) : d X (twist X a) = -twist X (d X a) := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik];abel
  | init p ps =>
    cases ps with
    | nil => rw [twist_simplex,List.length_nil,sign_zero,d_point,map_zero,neg_zero]
    | cons y ys =>
      rw [twist_simplex,sign_natural,List.length_cons,sign_succ,
        twist_grade (d_level (gen_degree p (y::ys)))]

lemma twist_eps (a : Normal X) : eps X (twist X a) = eps X a := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init p ps =>
    rw [twist_simplex,sign_natural]
    cases ps <;> simp

lemma d_product (a b : Normal G) : d G (a*b) = (d G a)*b + twist G a * d G b := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [neg_mul,map_neg,ih];abel
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik];abel
  | init x xs =>
    rw [twist_simplex]
    change d G (product _ _) = product _ _ + product (sign _ _ _) _
    rw [product_leibniz (gen_degree x xs),mul_left_sign]

def involution (G : Type) [Monoid G] : Normal G →+* Normal G where
  toAddMonoidHom := twist G
  map_one' := twist_simplex 1 []
  map_mul' := twist_mul

def augmentationMap (G : Type) [Monoid G] : Normal G →+* ℤ where
  toAddMonoidHom := eps G
  map_one' := eps_point 1
  map_mul' a b := mix_eps (·*·) a b

def ringData (G : Type) [Monoid G] : FiniteOrderTools.Wall.DGA (Normal G) where
  d := d G
  s := involution G
  e := augmentationMap G
  involutive := twist_twice
  degree := twist_boundary
  Leibniz := d_product
  square := d_sq
  even := twist_eps
  kills := eps_d

end FiniteOrderTools.Refinement.Tuples
