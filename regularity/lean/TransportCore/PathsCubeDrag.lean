import TransportCore.PathsCubeCompare

/-! Contraction along the outermost coordinate, with no support cutoffs. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement Refinement.Tuples
open scoped Classical

variable {A X : Type} [AddCommGroup A] {n : ℕ}

def erase : Grid (n+1) A →+ Grid n A := split (fun _ => AddMonoidHom.id _) (fun _ => 0)

lemma erase_H (i : ℕ) (u : Grid n A) : erase (H i u) = u := by rw [erase,split_H];rfl
lemma erase_V (i : ℕ) (u : Grid n A) : erase (V i u) = 0 := by rw [erase,split_V];rfl

def strip (i : ℕ) : Grid n A →+ Grid (n+1) A := ∑ k ∈ Finset.range i, V k
def drag : Grid (n+1) A →+ Grid (n+1) A := split strip (fun _ => 0)

lemma drag_H (i : ℕ) (u : Grid n A) : drag (H i u) = strip i u := by rw [drag,split_H]
lemma drag_V (i : ℕ) (u : Grid n A) : drag (V i u) = 0 := by rw [drag,split_V];rfl

lemma strip_succ (i : ℕ) (u : Grid n A) : strip (i+1) u = strip i u + V i u := by
  rw [strip,Finset.sum_range_succ,AddMonoidHom.add_apply];rfl

lemma strip_sum (i : ℕ) (u : Grid n A) : strip i u = ∑ k ∈ Finset.range i, V k u := by
  induction i with
  | zero => simp [strip]
  | succ i ih => rw [strip_succ,ih,Finset.sum_range_succ]

lemma diff_strip (d : A →+ A) (i : ℕ) (u : Grid n A) :
    diff d (n+1) (strip i u) = H i u - H 0 u - strip i (diff d n u) := by
  induction i with
  | zero => simp [strip]
  | succ i ih => rw [strip_succ,map_add,ih,diff_V,strip_succ];abel

lemma split_induction {P : Grid (n+1) A → Prop} (u : Grid (n+1) A) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (point : ∀ i (v : Grid n A), P (H i v))
    (edge : ∀ i (v : Grid n A), P (V i v)) : P u := by
  induction u using Finsupp.induction with
  | zero => exact zero
  | single_add c z w _ _ ih =>
    refine add _ _ ?_ ih
    cases c with
    | point i c => rw [← H_one];exact point _ _
    | edge i c => rw [← V_one];exact edge _ _

lemma diff_erase (d : A →+ A) (u : Grid (n+1) A) :
    diff d n (erase u) = erase (diff d (n+1) u) := by
  induction u using split_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | point i v => rw [erase_H,diff_H,erase_H]
  | edge i v => rw [erase_V,map_zero,diff_V,map_sub,map_sub,erase_H,erase_H,erase_V,sub_self,sub_zero]

lemma drag_homotopy (d : A →+ A) (u : Grid (n+1) A) :
    diff d (n+1) (drag u) + drag (diff d (n+1) u) = u - H 0 (erase u) := by
  induction u using split_induction with
  | zero => simp
  | add _ _ a b =>
    simp only [map_add];rw [add_add_add_comm,a,b];abel
  | point i v => rw [drag_H,diff_strip,diff_H,drag_H,erase_H,sub_add_cancel]
  | edge i v =>
    rw [drag_V,map_zero,zero_add,diff_V,map_sub,map_sub,drag_H,drag_H,drag_V,erase_V,
      strip_succ,map_zero];abel

def mass (n : ℕ) : Grid n A →+ A :=
  liftAddHom fun c => if c.dim = 0 then AddMonoidHom.id _ else 0

lemma mass_single (c : Cell n) (v : A) :
    mass n (single c v) = if c.dim=0 then v else 0 := by
  rw [mass,liftAddHom_apply_single];split <;> rfl

lemma mass_H (i : ℕ) (u : Grid n A) : mass (n+1) (H i u) = mass n u := by
  apply each_eq ((mass _).comp (H i)) (mass _)
  intro c _
  rw [AddMonoidHom.comp_apply,H_one,mass_single,mass_single,dim_point]

lemma mass_V (i : ℕ) (u : Grid n A) : mass (n+1) (V i u) = 0 := by
  apply each_eq ((mass _).comp (V i)) 0
  intro c _
  rw [AddMonoidHom.comp_apply,V_one,mass_single,dim_edge,ite_eq_right (by omega)];rfl

lemma mass_erase (u : Grid (n+1) A) : mass n (erase u) = mass (n+1) u := by
  induction u using split_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | point i v => rw [erase_H,mass_H]
  | edge i v => rw [erase_V,map_zero,mass_V]

lemma mass_base (u : Grid 0 A) : single Cell.unit (mass 0 u) = u := by
  apply each_eq ((singleAddHom Cell.unit).comp (mass _)) (AddMonoidHom.id _)
  intro c _
  cases c
  rw [AddMonoidHom.comp_apply,mass_single,dim_unit,ite_eq_left rfl];rfl

lemma mass_segment (i : ℕ) (z : A) : mass 1 (segment i z) = 0 := by
  rw [segment_sum,map_sum]; apply Finset.sum_eq_zero
  intro k _
  rw [edge_value,mass_V]

lemma mass_vertex (i : ℕ) (z : A) : mass 1 (atVertex i z) = z := by
  rw [vertex_value,mass_H,mass_single,dim_unit,ite_eq_left rfl]

lemma mass_axis (p : X → ℕ) (z : Raw X) : mass 1 (axis p z) = z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | neg _ a => simp only [map_neg,a]
  | of l =>
    change mass 1 (axis p (word l)) = word l
    rcases l with _|⟨x,_|⟨y,xs⟩⟩
    · rw [axis_empty,mass_vertex]
    · rw [axis_point,mass_vertex]
    · rw [axis_step,map_add,map_sub,mass_vertex,mass_segment,mass_segment,sub_zero,add_zero]

lemma mass_append (p : X → ℕ) (u : Grid n (Raw X)) :
    mass (n+1) (append false (axis p) n u) = mass n u := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | base z => rw [append_base,mass_axis,mass_single,dim_unit,ite_eq_left rfl]
  | point i v ih => rw [append_H,mass_H,ih,mass_H]
  | edge i v _ => rw [append_V,mass_V,mass_V]

lemma mass_project (p : X → ℕ) (n : ℕ) (z : Raw X) : mass n (project p n z) = z := by
  induction n with
  | zero => rw [project_zero,mass_single,dim_unit,ite_eq_left rfl]
  | succ n ih => rw [project_next,mass_append,ih]

lemma mass_plain {B : Type} [AddCommGroup B] (f : A →+ B) (u : Grid n A) :
    mass n (plain f n u) = f (mass n u) := by
  apply each_eq ((mass _).comp (plain f _)) (f.comp (mass _))
  intro c _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,plain_single,mass_single,mass_single]
  split
  · rfl
  · exact (map_zero _).symm

lemma mass_collapse (p : X → ℕ) (n : ℕ) (z : Raw X) :
    mass n (collapse p n z) = aug X z := by
  rw [collapse,AddMonoidHom.comp_apply,mass_plain,mass_project]

end FiniteOrderTools.Paths.Cube
