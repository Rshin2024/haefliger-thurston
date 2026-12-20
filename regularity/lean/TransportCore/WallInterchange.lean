import TransportCore.WallSwap

/-! The shuffle is multiplicative for the signed tensor product. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


lemma pair_natural (f : X → Z) (g : Y → W) (a : Normal X) (b : Normal Y) :
    pair (induced f a) (induced g b) = induced (Prod.map f g) (pair a b) := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | init x xs =>
    induction b using normal_induction with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih ik => simp only [map_add,ih,ik]
    | init y ys =>
      rw [induced_simplex,induced_simplex,pair_simplex,pair_simplex,induced_q,reindex_shuffle]

lemma pair_as_mix (a : Normal X) (b : Normal Y) : mix Prod.mk a b = pair a b :=
  induced_id _

variable {G H : Type} [Monoid G] [Monoid H]

def embedL (H : Type) [One H] (x : G) := (x,(1:H))
def embedR (G : Type) [One G] (y : H) := ((1:G),y)

lemma push_product (f : G → H) (hf : ∀ x y, f (x*y) = f x * f y) (a b : Normal G) :
    induced f (product a b) = product (induced f a) (induced f b) := by
  unfold product
  rw [pair_natural,induced_comp,induced_comp]
  congr 2
  exact funext fun (p : G × G) => hf p.1 p.2

lemma split_pair (a : Normal G) (b : Normal H) :
    pair a b = product (induced (embedL H) a) (induced (embedR G) b) := by
  rw [product,pair_natural,induced_comp]
  conv => lhs;rw [←induced_id (pair a b)]
  congr 2
  funext p
  simp [Prod.map,embedL,embedR]

lemma split_swap {a : Normal G} {b : Normal H} (ha : a ∈ level G n) (hb : b ∈ level H m) :
    product (induced (embedR G) b) (induced (embedL H) a) =
      sign _ (m*n) (product (induced (embedL H) a) (induced (embedR G) b)) := by
  rw [←split_pair,←pair_as_mix,symmetry _ ha hb, Nat.mul_comm,sign_twice]
  unfold product mix
  rw [pair_natural,induced_comp]
  congr 2
  funext p
  simp [Prod.map,embedL,embedR,Function.uncurry,flip]

lemma mul_left_sign (a b : Normal G) (n : ℕ) :
    product (sign _ n a) b = sign _ n (product a b) := mix_left_sign (·*·) _ _ _

lemma mul_right_sign (a b : Normal G) (n : ℕ) :
    product a (sign _ n b) = sign _ n (product a b) := mix_right_sign (·*·) _ _ _

theorem interchange (a : Normal G) (b : Normal H)
    {x : Normal G} {y : Normal H} (hx : x ∈ level G n) (hy : y ∈ level H m) :
    product (pair a y) (pair x b) = sign _ (m*n) (pair (product a x) (product y b)) := by
  rw [split_pair,split_pair x,split_pair (product a x)]
  have l : ∀ u v : G, embedL H (u*v) = embedL H u * embedL H v := by
    intro u v; simp [embedL]
  have r : ∀ u v : H, embedR G (u*v) = embedR G u * embedR G v := by
    intro u v; simp [embedR]
  rw [push_product _ l,push_product _ r,product_assoc,←product_assoc (induced (embedR G) y),
    split_swap hx hy,mul_left_sign,mul_right_sign]
  simp only [product_assoc]

end FiniteOrderTools.Refinement.Tuples
