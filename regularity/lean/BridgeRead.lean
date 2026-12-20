import WallOneContraction

/-! Right-linear comparisons from a free column module to the
coefficient algebra itself. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}


def read (v : I → Normal G) : Col I G →+ Normal G :=
  liftAddHom (fun i => AddMonoidHom.mulLeft (v i))

lemma read_single (v : I → Normal G) (i : I) (a : Normal G) :
    read v (single i a) = v i*a := liftAddHom_apply_single _ _ _

lemma read_act (v : I → Normal G) (a : Normal G) (x : Col I G) :
    read v (Wall.act a x) = read v x * a := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i b _ _ _ ih =>
    rw [map_add,map_add,ih,act_single,read_single,map_add,read_single,add_mul,mul_assoc]

lemma read_same {v w : I → Normal G} (e : ∀ i, h i < n → v i = w i)
    (a : x ∈ low (Normal G) h n) : read v x = read w x := by
  apply column_eq
  intro i u
  rw [read_single,read_single,e i (low_iff.mp a i u)]

lemma read_degree {v : I → Normal G} (w : ∀ i, v i ∈ level G (h i))
    (a : x ∈ graded (shape G) h n) : read v x ∈ level G n := by
  apply column_mem
  intro i u
  rw [read_single]
  obtain ⟨t,k⟩ := degree_entry a i u
  have e := (shape G).mul (w i) k
  rwa [Nat.add_sub_of_le t] at e

lemma read_chain (X : Matrix (shape G) h) {v : I → Normal G}
    (w : ∀ i, v i ∈ level G (h i))
    (c : ∀ i, h i < n → d G (v i) = read v (X.row i))
    (a : x ∈ low (Normal G) h n) : d G (read v x) = read v (X.d x) := by
  apply column_eq ((d G).comp (read v)) ((read v).comp X.d)
  intro i u
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,read_single,Matrix.d,total_single,
    map_add,read_single,read_act,d_product,twist_grade (w _),c i (low_iff.mp a i u),
    ←sign_left,sign_right,add_comm]
  rfl

lemma vertex_term (z : ℤ) :
    (HaefligerThurston.Refinement.Tuples.augmentation (1:G)).unit z =
      z • (1:Normal G) := by
  change HaefligerThurston.Refinement.Tuples.q G (z • word [1]) = _
  rw [map_zsmul];rfl

lemma cone_one (x : Normal G) :
    d G (cone 1 x) + cone 1 (d G x) = x - eps G x • 1 := by
  rw [HaefligerThurston.Refinement.Tuples.contraction,vertex_term]

end HaefligerThurston.Wall.Tuples.Bridge
