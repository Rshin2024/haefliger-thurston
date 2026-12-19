import FiniteSlotAWCut

/-!
# Only proper faces require the relative partial contraction
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Relative
open Placement.Linear Placement.Linear.Model
open Refinement (sign sign_succ)
open Refinement.Tuples
open AffinePlot.Stairs (vector_of_length)

variable {M N L : Model} {A : Action M} {J : Type} {n m p : ℕ}
  (F : Placement.Linear.Pairing M N L) {P : M.A →+ M.A}
  {Q : Equations A J} {B : Faces M}

lemma face_mem (T : Test A) {x y : M.obj p} (h : T.same x y)
    (hx : x ∈ B.label p) (hy : y ∈ B.label p) {u : List (Fin (p+1))} (e : u.length = n+1) :
    Model.simplex x (word u) - Model.simplex y (word u) ∈ B.space n ⊓ T.ker n := by
  obtain ⟨v,rfl⟩ := vector_of_length u e
  rw [simplex_vector,simplex_vector]
  exact ⟨(B.space _).sub_mem (B.gen_space (B.pull hx v)) (B.gen_space (B.pull hy v)),
    pair_gen (R:=T.same) (T.pull h v)⟩

lemma last_face (a : N.obj p) (i : Fin (p+1)) :
    Model.simplex a (word [i]) = gen (N.base 0) := by
  have he : [i] = List.ofFn (fun _ : Fin 1 => i) := by rw [List.ofFn_succ,List.ofFn_zero]
  rw [he,simplex_vector]
  exact congrArg gen (N.vertex _)

lemma aux_step (hp : Q.Primitive B p P) {x y : M.obj p} (h : Q.compact.same x y)
    (hx : x ∈ B.label p) (hy : y ∈ B.label p) (a : N.obj p)
    (s : List (Fin (p+1))) (i : Fin (p+1)) (t : List (Fin (p+1)))
    (e : p = s.length + t.length) :
    L.d ((aux F P x a - aux F P y a) (s++[i]) (i::t)) +
        Cut.delta (aux F P x a - aux F P y a) (s++[i]) (i::t) =
      (F.direct x a - F.direct y a) (s++[i]) (i::t) := by
  rw [delta_sub,aux_delta,aux_delta]
  simp only [Pi.sub_apply,Pairing.direct,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  rw [aux_sub]
  by_cases he : s.length < p
  · have hm := face_mem Q.compact h hx hy (u:=s++[i]) (n:=s.length)
      (by rw [List.length_append,List.length_singleton])
    have hz := Q.compact.ker_block (hp.compact _ he _ hm.1 hm.2)
    have ha := Pairing.simple_block a (i::t) (List.length_cons ..)
    rw [F.leibniz hz ha,sign_succ]
    have hq := congrArg (fun z => F.cross z (Model.simplex a (word (i::t))))
      (hp.formula _ he _ hm.1 hm.2)
    simp only [map_add,AddMonoidHom.add_apply] at hq
    simp only [map_sub,AddMonoidHom.sub_apply] at hq ⊢
    abel_nf at hq ⊢
    exact hq
  · have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    simp only [last_face,d_vertex,F.cross_right,map_zero,add_zero,sub_zero]

end HaefligerThurston.FiniteSlot.Relative
