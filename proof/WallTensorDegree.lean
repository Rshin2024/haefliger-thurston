import WallTensorHomotopy

/-! Degree of the contraction after unshuffling and its identity on
every column with coefficients in the signed shuffle image. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable {X : Matrix (shape F) h} {Y : Matrix (shape G) l} {s : Mark X} {t : Mark Y}
    (A : Contraction s) (B : Contraction t)


lemma bridge_grade (u : x ∈ graded (shape F) h n) (v : y ∈ graded (shape G) l m) :
    bridge A B x y ∈ graded (shape (F × G)) (ht h l) (n+m+1) := by
  rw [bridge_eq]
  apply AddSubgroup.add_mem
  · rw [show n+m+1=n+1+m by omega]
    exact merge_grade (A.degree u) v
  · cases n with
    | zero =>
      rw [zero_add]
      have w := merge_grade s.base_gr (B.degree v)
      rw [zero_add] at w
      exact AddSubgroup.zsmul_mem _ w _
    | succ n =>
      rw [s.eps_positive u,zero_smul];exact AddSubgroup.zero_mem _

lemma on_grade {z : Col (I × J) (F × G)}
    (hz : z ∈ graded (shape (F × G)) (ht h l) n) :
    onImage A B z ∈ graded (shape (F × G)) (ht h l) (n+1) := by
  apply column_mem
  rintro ⟨i,j⟩ hi
  obtain ⟨a,w⟩ := degree_entry hz _ hi
  rw [onImage,decode,liftAddHom_apply_single]
  dsimp only [ht] at w a
  change z (i,j) ∈ level _ _ at w
  apply map_of_span _ w
  rintro _ ⟨v,e,_,rfl⟩
  rw [aw_simplex]
  apply cut_control _ _ e (S:=Set.univ) (T:=Set.univ) (fun _ _ => ⟨trivial,trivial⟩)
  intro k r c x hx y hy
  change bridge A B (single i (turn F (l j) x)) (single j y) ∈ _
  rw [turn_val hx]
  rw [show n+1=(h i+k)+(l j+r)+1 by omega]
  exact bridge_grade A B (single_degree _ _ rfl (sign_mem _ hx)) (single_degree _ _ rfl hy)

lemma on_sub {z : Col (I × J) (F × G)} (v : z ∈ sub I J F G) :
    (matrix X Y).d (onImage A B z) + onImage A B ((matrix X Y).d z) =
      z - (mark s t).eps z • (mark s t).base := by
  let q : Col (I × J) (F × G) →+ Col (I × J) (F × G) := {
    toFun w := w - (mark s t).eps w • (mark s t).base
    map_zero' := by simp
    map_add' x y := by rw [map_add,add_smul];abel }
  let w := ((matrix X Y).d.comp (onImage A B) + (onImage A B).comp (matrix X Y).d) - q
  change _ = q z
  apply sub_eq_zero.mp
  change z ∈ w.ker
  apply generated h l _ v
  intro n m x hx y _
  apply AddMonoidHom.mem_ker.mpr
  exact sub_eq_zero.mpr (on_chain A B hx y)

end HaefligerThurston.Wall.Tuples.Tensor
