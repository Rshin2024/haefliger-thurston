import WallTensorImage
import WallBarContract

/-! The augmentation and the sole bottom generator on the product. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable {X : Matrix (shape F) h} {Y : Matrix (shape G) l} (s : Mark X) (t : Mark Y)


lemma turn_eps (j : ℕ) (a : Normal F) :
    (ringData F).e (turn F j a) = (ringData F).e a := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
  | init u us =>
    cases us with
    | nil => rw [turn_val (gen_degree u []),List.length_nil,mul_zero,sign_zero]
    | cons v vs =>
      rw [turn_val (gen_degree u (v::vs))]
      exact ((shape F).positive (n:=vs.length)
        (sign_mem _ (gen_degree u (v::vs)))).trans
        ((shape F).positive (n:=vs.length) (gen_degree u (v::vs))).symm

lemma weight_pair (l : J → ℕ) (i : I) (j : J) (x : Col I F) (y : Col J G) :
    weight (ringData (F × G)) (i,j) (merge l x y) =
      weight (ringData F) i x * weight (ringData G) j y := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add r a _ _ _ ih =>
    rw [map_add,AddMonoidHom.add_apply,map_add,ih,map_add,add_mul]
    congr 1
    clear ih
    induction y using Finsupp.induction with
    | zero => simp
    | single_add q b _ _ _ ik =>
      rw [map_add,map_add,ik,map_add (weight _ j),mul_add,merge_single]
      congr 1
      rw [weight_val,weight_val,weight_val]
      by_cases u : i=r
      · subst r
        by_cases v : j=q
        · subst q
          rw [single_eq_same,single_eq_same,single_eq_same,
            show (ringData (F × G)).e (pair (turn F (l j) a) b) =
              (ringData F).e (turn F (l j) a) * (ringData G).e b from
                by rw [←pair_as_mix];exact mix_eps Prod.mk (turn F (l j) a) b,turn_eps]
        · rw [single_eq_of_ne (show (i,j) ≠ (i,q) by simp [v]),single_eq_of_ne v,
            map_zero,map_zero,mul_zero]
      · rw [single_eq_of_ne (show (i,j) ≠ (r,q) by simp [u]),single_eq_of_ne u,
          map_zero,map_zero,zero_mul]

lemma bottom (p : I × J) :
    ht h l p = 0 ↔ p = (s.at0,t.at0) := by
  rcases p with ⟨i,j⟩
  simp [ht,s.unique,t.unique]

def mark : Mark (matrix X Y) where
  at0 := (s.at0,t.at0)
  unique := bottom s t
  cycles p := by
    intro r er
    rw [(bottom s t r).mp er]
    change weight (ringData (F × G)) (s.at0,t.at0) (row X Y p) = 0
    rw [row,map_add,sign_natural,weight_pair,weight_pair,
      show weight (ringData F) s.at0 (X.row p.1) = 0 from s.cycles _ _ s.low0,
      show weight (ringData G) t.at0 (Y.row p.2) = 0 from t.cycles _ _ t.low0,
      zero_mul,mul_zero,map_zero,zero_add]

lemma mark_base :
    (mark s t).base = merge l s.base t.base :=
  (merge_node l s.at0 t.at0).symm

lemma mark_eps (x : Col I F) (y : Col J G) :
    (mark s t).eps (merge l x y) = s.eps x * t.eps y := weight_pair l _ _ _ _

end HaefligerThurston.Wall.Tuples.Tensor
