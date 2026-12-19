import HigherRealTorusSection
import HigherRealTorusTemplates

/-! The inhomogeneous bar convention and the right-normalized
homogeneous convention of the matrix complex. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Homogeneous IntegralBar Refinement Refinement.Tuples

variable {G X B : Type} [Group G] [AddCommGroup B] {n : ℕ}

lemma of_length {v : List X} (h : v.length = n) : ∃ a : Vec X n, List.ofFn a = v := by
  subst n;exact ⟨v.get,List.ofFn_get _⟩

open Classical in
def build (n : ℕ) (f : Vec X n → B) : Raw X →+ B :=
  FreeAbelianGroup.lift fun v => if h : v.length = n then f (of_length h).choose else 0

lemma build_on (f : Vec X n → B) (v : Vec X n) :
    build n f (word (List.ofFn v)) = f v := by
  classical
  rw [build,word,FreeAbelianGroup.lift_apply_of,dite_eq_left List.length_ofFn]
  exact congrArg f (List.ofFn_injective (of_length List.length_ofFn).choose_spec)

lemma build_off (f : Vec X n → B) (v : List X) (h : v.length ≠ n) :
    build n f (word v) = 0 := by
  rw [build,word,FreeAbelianGroup.lift_apply_of,dite_eq_right h]

lemma faces_fn (v : Vec X (n+1)) :
    faces (List.ofFn v) = ∑ i : Fin (n+1), (-1:ℤ)^i.val • word (List.ofFn (v ∘ i.succAbove)) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, faces_cons,faces_nil,map_zero,sub_zero,Fin.sum_univ_succ]
    simp
  | succ n ih =>
    obtain ⟨x,w,rfl⟩ : ∃ x w, v = Fin.cons x w := ⟨v 0,Fin.tail v,(Fin.cons_self_tail v).symm⟩
    have he {k : ℕ} (y : X) (u : Vec X k) : List.ofFn (Fin.cons y u) = y::List.ofFn u := by
      rw [List.ofFn_succ];simp
    rw [he x w,faces_cons,Fin.sum_univ_succ,ih,map_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.succAbove_zero,Fin.cons_comp_succ,
      Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Fin.cons_comp_succ_succAbove,he,
      map_zsmul,prepend_word]
    rfl

def edge (v : Vec G (n+1)) : Vec G n := edges (fun i => (v i)⁻¹)
def vertices (a : Vec G n) : Vec G (n+1) :=
  fun i => (Fin.partialProd a i)⁻¹ * Fin.partialProd a (Fin.last n)

lemma edge_apply (v : Vec G (n+1)) (i : Fin n) :
    edge v i = v i.castSucc * (v i.succ)⁻¹ := by simp [edge,edges]

lemma edge_shift (v : Vec G (n+1)) (g : G) :
    edge ((fun x => x*g) ∘ v) = edge v := by
  ext i; simp [edge_apply,mul_assoc]

lemma last_vertices (a : Vec G n) : vertices a (Fin.last n) = 1 := inv_mul_cancel _

lemma edge_vertices (a : Vec G n) : edge (vertices a) = a := by
  rw [show vertices a = (fun x => x * Fin.partialProd a (Fin.last n)) ∘
    (fun i => (Fin.partialProd a i)⁻¹) from rfl,edge_shift]
  simp only [edge,inv_inv,edges_prod]

lemma vertices_edge (v : Vec G (n+1)) :
    vertices (edge v) = fun i => v i * (v (Fin.last n))⁻¹ := by
  have h (i : Fin (n+1)) : (v 0)⁻¹ * Fin.partialProd (edge v) i = (v i)⁻¹ :=
    congrFun (prod_edges (fun j => (v j)⁻¹)) i
  ext i
  rw [vertices,← inv_inv (v i),← h i,← h (Fin.last n)]
  group

lemma last_fn (v : Vec G (n+1)) : last (List.ofFn v) = v (Fin.last n) := by
  rw [last,List.ofFn_succ',List.concat_eq_append]
  simp

lemma oriented (v : Vec G (n+1)) :
    List.ofFn (vertices (edge v)) = Refinement.Tuples.normalize (List.ofFn v) := by
  rw [Refinement.Tuples.normalize,List.map_ofFn,last_fn,vertices_edge];rfl

lemma edge_head (v : Vec G (n+2)) :
    edge (v ∘ (0 : Fin (n+2)).succAbove) = fun i => edge v i.succ := by
  ext i;rw [edge_apply,edge_apply];rfl

lemma edge_merge (v : Vec G (n+2)) (j : Fin (n+1)) :
    edge (v ∘ j.succ.succAbove) = Fin.contractNth j (·*·) (edge v) := by
  have he : (fun i => (v (j.succ.succAbove i))⁻¹) =
      Homogeneous.L (v 0)⁻¹ ∘ Fin.partialProd (Fin.contractNth j (·*·) (edge v)) := by
    rw [Fin.partialProd_contractNth]
    exact funext fun i => congrFun (prod_edges (fun k => (v k)⁻¹)) (j.succ.succAbove i) |>.symm
  change edges (fun i => (v (j.succ.succAbove i))⁻¹) = _
  rw [he,edges_L,edges_prod]

def edgeRaw (G : Type) [Group G] (n : ℕ) : Raw G →+ Chains ℤ G n :=
  build (n+1) (fun v => gen ℤ (edge v))

lemma edgeRaw_on (v : Vec G (n+1)) :
    edgeRaw G n (word (List.ofFn v)) = gen ℤ (edge v) := build_on _ _

lemma edgeRaw_faces (v : Vec G (n+2)) :
    edgeRaw G n (faces (List.ofFn v)) = IntegralBar.d (gen ℤ (edge v)) := by
  rw [faces_fn,map_sum,Fin.sum_univ_succ,d_gen]
  simp only [map_zsmul,edgeRaw_on,edge_head,edge_merge,Fin.val_zero,pow_zero,one_smul,
    Fin.val_succ]

end HaefligerThurston.Prelim
