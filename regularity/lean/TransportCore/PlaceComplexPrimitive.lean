import TransportCore.PlaceComplexMap

/-!
# An additive partial contraction of the reduced plot chains

Choose primitives on single simplices after subtracting the already
prescribed value on their boundaries. The output lies in the reduced
complex. The equation is used only below the induction degree.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Model
open Refinement FreeAbelianGroup Assembly

variable {M : Model} {n p : ℕ}

open scoped Classical in
def pick (M : Model) (n : ℕ) (z : M.A) :=
  if h : ∃ y ∈ M.grade n, M.d y = z then h.choose else 0

lemma pick_mem (M : Model) (n : ℕ) (z : M.A) : M.pick n z ∈ M.grade n := by
  classical
  unfold pick
  split
  · rename_i h
    exact h.choose_spec.1
  · exact AddSubgroup.zero_mem _

lemma pick_spec {z : M.A} (h : ∃ y ∈ M.grade n, M.d y = z) : M.d (M.pick n z) = z := by
  classical
  rw [pick,dite_eq_left h]
  exact h.choose_spec.2

def primal (M : Model) : ∀ n, M.obj n → M.A
  | 0,_ => 0
  | n+1,x => M.pick (n+2) (red x -
      ∑ j : Fin (n+2), (-1:ℤ)^j.val • primal M n (M.pull x j.succAbove))

def primitive (M : Model) : M.A →+ M.A := extend M.primal

lemma primal_gen (x : M.obj n) : M.primitive (gen x) = M.primal n x := extend_gen _ x

lemma primal_succ (x : M.obj (n+1)) :
    M.primitive (gen x) = M.pick (n+2) (red x - M.primitive (M.d (gen x))) := by
  rw [primal_gen,primal,d_succ,map_sum]
  simp only [map_zsmul,primal_gen]

lemma primitive_mem {z : M.A} (hz : z ∈ M.block n) : M.primitive z ∈ M.grade (n+1) := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  cases n with
  | zero => rw [primal_gen,primal];exact AddSubgroup.zero_mem _
  | succ n => rw [primal_succ]; exact pick_mem _ _ _

theorem primitive_eq (low : Basis.AcyclicBelow M.complex p)
    (hn : n < p) {z : M.A} (hz : z ∈ M.block n) :
    M.d (M.primitive z) + M.primitive (M.d z) = M.clean z := by
  induction n generalizing z with
  | zero =>
    apply eq_of_span (f:=M.d.comp M.primitive + M.primitive.comp M.d) (g:=M.clean) _ hz
    rintro _ ⟨x,rfl⟩
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,primal_gen,
      primal,d_vertex,map_zero,map_zero,add_zero,clean_gen,M.vertex x,red_base]
  | succ n ih =>
    apply eq_of_span (f:=M.d.comp M.primitive + M.primitive.comp M.d) (g:=M.clean) _ hz
    rintro _ ⟨x,rfl⟩
    have hd := d_block (gen_mem x)
    have hm := (M.grade (n+1)).sub_mem (red_mem x) (primitive_mem hd)
    have e := ih (by omega) hd
    rw [d_sq,map_zero,add_zero,clean_d,clean_gen] at e
    have hh : M.d (red x - M.primitive (M.d (gen x))) = 0 := by rw [map_sub,e,sub_self]
    have hb := M.complex.fill (n+1) (low _ (by omega) hn) hm hh
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      primal_succ,pick_spec (M:=M) hb,sub_add_cancel,clean_gen]

end FiniteOrderTools.Placement.Linear.Model
