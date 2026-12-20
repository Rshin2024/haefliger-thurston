import FiniteSlotMixed

/-!
# The partial-contraction homotopy preserves the marked kernel
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear Placement.Linear.Model
open Placement.Linear.Pairing (ord ord_length)
open Refinement.Tuples Relative

variable {M N L : Model} {A : Action M} {C : Action N} {J : Type} {n p : ℕ}
  (F : Product M N L) {P : M.A →+ M.A}
  {Q : Equations A J} {B : Faces M}

lemma correction_kernel (R : Test C) (hp : Q.Primitive B p P)
    {x y : M.obj p} (h : Q.compact.same x y)
    (hx : x ∈ B.label p) (hy : y ∈ B.label p) (a : N.obj p) :
    correction F.mix P x a - correction F.mix P y a ∈ F.ker Q.compact R (p+1) := by
  rw [correction,correction,← run_sub]
  apply Cut.run_mem
  intro s i t e
  have hl : p+1 = s.length + (t.length+1) := by
    simpa only [List.nil_append,ord_length,List.length_append,List.length_cons] using
      congrArg List.length e
  simp only [Pi.sub_apply,aux_sub]
  by_cases he : s.length < p
  · have hm := face_mem Q.compact h hx hy (u:=s++[i]) (n:=s.length)
      (by rw [List.length_append,List.length_singleton])
    have hk := hp.compact _ he _ hm.1 hm.2
    have hz := Q.compact.ker_block hk
    have ha := Pairing.simple_block a (i::t) (List.length_cons ..)
    have hc := F.mix.cross_grade hz ha
    rw [show s.length+1+t.length = p+1 by omega] at hc
    refine (F.ker_iff _ _).mpr ⟨hc,?_⟩
    rw [F.observe_cross,((Q.compact.ker_iff).mp hk).2,map_zero,AddMonoidHom.zero_apply]
  obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
  rw [last_face,F.mix.cross_right]
  exact AddSubgroup.zero_mem _

lemma paired_kernel (T : Test A) (R : Test C) {x y : L.obj p} (h : F.same T R x y) :
    F.mix.paired (F.first.f x) (F.second.f x) (Diagonal.trace _ (p+1) (AffinePlot.Stairs.ordered p)) -
    F.mix.paired (F.first.f y) (F.second.f y) (Diagonal.trace _ (p+1) (AffinePlot.Stairs.ordered p)) ∈
    F.ker T R (p+1) := by
  refine (F.ker_iff _ _).mpr ⟨AddSubgroup.sub_mem _
    (F.mix.paired_grade _ _ (Diagonal.trace_grade (vector_grade id)))
    (F.mix.paired_grade _ _ (Diagonal.trace_grade (vector_grade id))),?_⟩
  rw [map_sub,F.observe_diag T R h,sub_self]

lemma sweep_pair (C : Action N) (hp : Q.Primitive B p P)
    {x y : L.obj p} (h : F.same Q.compact (Test.exactly C) x y)
    (hx : F.first.f x ∈ B.label p) (hy : F.first.f y ∈ B.label p) :
    F.sweep P (gen x - gen y) ∈ F.ker Q.compact (Test.exactly C) (p+1) := by
  rw [map_sub,F.sweep_gen,F.sweep_gen,trace_eq,trace_eq,add_sub_add_comm]
  refine AddSubgroup.add_mem _ ?_ (F.paired_kernel _ _ h)
  rw [show F.second.f x = F.second.f y from h.2]
  exact F.correction_kernel _ hp h.1 hx hy _

def support (B : Faces M) (p : ℕ) := span L p (fun x => F.first.f x ∈ B.label p)

lemma sweep_kernel (C : Action N) (hp : Q.Primitive B p P)
    {z : L.A} (hz : z ∈ F.support B p) (h : z ∈ F.ker Q.compact (Test.exactly C) p) :
    F.sweep P z ∈ F.ker Q.compact (Test.exactly C) (p+1) := by
  have he := restrict_pairs (F.same_equiv Q.compact (Test.exactly C) _) hz h
  apply Refinement.map_of_span _ he
  rintro _ ⟨x,y,⟨hx,hy,hxy⟩,rfl⟩
  exact F.sweep_pair C hp hxy hx hy

end HaefligerThurston.FiniteSlot.Product
