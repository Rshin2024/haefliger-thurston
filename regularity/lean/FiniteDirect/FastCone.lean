import FiniteDirect.Order
import FiniteDirect.FastConeBase

/-! Contract a finite family of framed transverse data to its common source. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast.Cone
open scoped Topology unitInterval
open Hur Nerve Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
    {d : FramedCover n m X} {f : C(X,Model n)} {M : C(X,FiniteGerms.GL (Model n))}
    (s : Cone d f M)

def transported (j : IX (m+1)) (x : X) : FiniteGerms.GL (Model n) :=
  derivative (s.strand j x) * M x

lemma transported_cont (j : IX (m+1)) :
    ContinuousOn (s.transported j) (domain d j) :=
  (continuous_derivative.comp_continuousOn (s.strand_cont j)).mul M.continuous.continuousOn

lemma transported_zero (x : X) : s.transported 0 x = M x := by
  change derivative (unit (f x)) * M x = M x
  rw [derivative_unit,one_mul]

lemma transported_succ (i : IX m) (x : X) (hi : x ∈ d.U i) :
    s.transported i.succ x = d.M i x := by
  rw [transported,strand,Fin.cons_succ]
  exact s.frame i x hi

lemma transported_arrow (i j : IX (m+1)) (x : X)
    (hi : x ∈ domain d i) (hj : x ∈ domain d j) :
    derivative (s.arrow i j x) * s.transported i x = s.transported j x := by
  rw [s.arrow_eq _ _ _ hi hj]
  have e : tgt (inverse (s.strand i x)) = src (s.strand j x) :=
    (tgt_inverse _).trans ((s.link i x hi).start.trans (s.link j x hj).start.symm)
  change derivative (comp (inverse (s.strand i x)) (s.strand j x) e) *
    (derivative (s.strand i x) * M x) = derivative (s.strand j x) * M x
  rw [derivative_comp, derivative_inverse, mul_assoc, inv_mul_cancel_left]

/-- Reserve the first vertex for the source on the whole cylinder. -/
def joined : FramedCover n (m+1) (I × X) where
  U i := Prod.snd ⁻¹' domain d i
  isOpen i := (domain_open d i).preimage continuous_snd
  v i z := object d f i z.2
  a i j z := s.arrow i j z.2
  M i z := s.transported i z.2
  cv i := (object_cont d f i).comp continuous_snd.continuousOn (fun _ h => h)
  ca i j := (s.arrow_cont i j).comp continuous_snd.continuousOn (fun _ h => h)
  cM i := (s.transported_cont i).comp continuous_snd.continuousOn (fun _ h => h)
  source i j z hi hj := by
    rw [s.arrow_eq i j z.2 hi hj]
    exact Link.start _
  target i j z hi hj := by
    rw [s.arrow_eq i j z.2 hi hj]
    exact Link.finish _
  identity i z hi := by
    rw [s.arrow_eq i i z.2 hi hi, Link.ratio_self]
    rfl
  product i j k z hi hj hk := by
    rw [s.arrow_eq i j z.2 hi hj, s.arrow_eq j k z.2 hj hk, s.arrow_eq i k z.2 hi hk]
    exact Link.ratio_witness _ _ _
  frame i j z hi hj := s.transported_arrow i j z.2 hi hj
  w := ⟨fun z => Sticks.join z.1 (d.w z.2),
    Sticks.continuity continuous_fst (d.w.continuous.comp continuous_snd)⟩
  support i := by
    cases i using Fin.cases with
    | zero => exact fun _ _ => mem_univ _
    | succ j =>
      let K := closure {x | (d.w x).val j ≠ 0}
      have h : closure {z : I × X | (Sticks.join z.1 (d.w z.2)).val j.succ ≠ 0} ⊆
          Prod.snd ⁻¹' K := by
        apply closure_minimal _ (isClosed_closure.preimage continuous_snd)
        intro z hz
        apply subset_closure
        exact fun e => hz ((Sticks.later _ _ j).trans (mul_eq_zero_of_right _ e))
      intro z hz
      change z.2 ∈ domain d j.succ
      rw [domain,Fin.cons_succ]
      exact d.support j (h hz)

lemma at_zero (x : X) : s.joined.realize (0,x) = vertex n (f x,M x) := by
  obtain ⟨t,ht⟩ := s.joined.matched (0,x)
  have h0 : (s.joined.w (0,x)).val 0 ≠ 0 := by
    change (Sticks.join 0 (d.w x)).val 0 ≠ 0
    simp [Sticks.first]
  have h (j : IX (m+1)) (hj : j ≠ 0) : (s.joined.w (0,x)).val j = 0 := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ i =>
      change (Sticks.join 0 (d.w x)).val i.succ = 0
      simp [Sticks.later]
  rw [s.joined.realize_eq _ t ht, first_only t _ h, (ht.1 0 h0).1, (ht.1 0 h0).2]
  change vertex n (f x, s.transported 0 x) = _
  rw [s.transported_zero]

omit [FiniteDirect.Regularity] in
lemma join_one (t : S m) : Sticks.join 1 t = Hur.insert 0 t := by
  apply Subtype.ext
  funext j
  cases j using Fin.succAboveCases 0
  · simp [Sticks.first,insert_zero]
  rw [insert_other,Fin.succAbove_zero_apply,Sticks.later]
  simp

lemma at_one (x : X) : s.joined.realize (1,x) = d.realize x := by
  obtain ⟨t,ht⟩ := s.joined.matched (1,x)
  have h (j : IX m) (hj : (d.w x).val j ≠ 0) : (s.joined.w (1,x)).val j.succ ≠ 0 := by
    change (Sticks.join 1 (d.w x)).val j.succ ≠ 0
    simpa only [Sticks.later, show (1 : I).val = (1:ℝ) from rfl, one_mul] using hj
  rw [s.joined.realize_eq _ t ht, show s.joined.w (1,x) = Sticks.join 1 (d.w x) from rfl,
    join_one,FramedString.point_face]
  symm
  apply d.realize_eq
  constructor
  · intro j hj
    have e := ht.1 _ (h j hj)
    change t.str.val.1 (Fin.succAbove 0 j) = d.v j x ∧ t.M (Fin.succAbove 0 j) = d.M j x
    rw [Fin.succAbove_zero_apply,e.1,e.2]
    change object d f j.succ x = _ ∧ s.transported j.succ x = _
    rw [object,Fin.cons_succ,s.transported_succ j x (d.active x j hj)]
    exact ⟨rfl,rfl⟩
  intro i j hi hj
  change t.str.val.2 (Fin.succAbove 0 i) (Fin.succAbove 0 j) = _
  rw [Fin.succAbove_zero_apply, Fin.succAbove_zero_apply, ht.2 _ _ (h i hi) (h j hj)]
  exact s.old_arrow i j x (d.active x i hi) (d.active x j hj)

include s in
theorem collapse : d.realize.Homotopic ((vertex n).comp (f.prodMk M)) := by
  symm
  exact ⟨{ toContinuousMap := s.joined.realize
           map_zero_left := s.at_zero
           map_one_left := s.at_one }⟩

include s in
theorem contract {p : Model n × FiniteGerms.GL (Model n)}
    (e : (f.prodMk M).Homotopic (ContinuousMap.const X p)) :
    ∃ y : Framed n, d.realize.Homotopic (ContinuousMap.const X y) :=
  ⟨vertex n p, s.collapse.trans ((ContinuousMap.Homotopic.refl _).comp e)⟩

end FiniteOrderTools.FiniteGerms.Fast.Cone
