import TransportCore.PathsPosCost

/-! Correction of a position discrepancy through a finite splitting,
including recovery of the original coefficients. -/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {X A : Type} [AddCommGroup A] {P : List X → Prop} {T U : A → Prop}
  {m w D F : ℕ} {r : Budget X} {u : Row X A} {e : A →+ A →₀ ℤ}

abbrev Named (P : List X → Prop) (T : A → Prop) :=
  Paid (@packWord A X) (fun q => T q.1 ∧ P q.2) (fun q => charge q.2)

lemma record_price (a : Cost P T (allot w D) u) (h : ∀ x, T x → Terms (unit U) F (e x)) :
    Named P U (allot (F*w) (F*D)) (record X e u) := by
  rw [← factor_allot]
  apply a.map
  rintro ⟨l,x⟩ ⟨b,k⟩
  rw [gen,record_single]
  apply priced_terms (h x k) (name l)
  rintro _ ⟨y,p,rfl⟩
  rw [name_one,one_smul]
  exact Paid.one (t:=(y,l)) ⟨p,b⟩

lemma record_fix (a : Cost P T r u) (h : ∀ x, T x → linear A (e x) = x) :
    recover X A (record X e u) = u := by
  induction a with
  | zero => simp
  | one h' => rw [gen,record_single,recover_name,h _ h'.2]
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | raise _ _ ih => exact ih

omit [AddCommGroup A] in
lemma named_good {v : A →₀ Raw X} (a : Named P U r v) : v ∈ held (Raw X) U := by
  apply a.mem
  intro t h
  exact held_single h.1 _

lemma recover_good {v : A →₀ Raw X} (a : Pack A P r v) (b : v ∈ held (Raw X) U) :
    Cost P U r (recover X A v) := by
  let f := Finsupp.filterAddHom (M:=Raw X) U
  have h : f v = v := (Finsupp.filter_eq_self_iff ..).mpr (fun _ ne =>
    b _ (Finsupp.mem_support_iff.mpr ne))
  rw [← h]
  refine a.change ((recover X A).comp f) ?_
  rintro ⟨x,l⟩ p
  change Cost _ _ _ (recover X A (Finsupp.filter U (single x (word l))))
  by_cases k : U x
  · rw [Finsupp.filter_single_of_pos U k,recover_single,attach_word]
    exact Paid.one (t:=(l,x)) ⟨p,k⟩
  rw [Finsupp.filter_single_of_neg U k,map_zero]
  exact Paid.empty

variable {q M : ℕ}

theorem integer_correct (s : Splits T U F) {z : Row ℕ A}
    (b : Cost (Cube.Source q M) T (allot w D) z) (a : pos ℕ A z = 0) :
    ∃ y, pos ℕ A y = z ∧ Cost (Cube.Source (q+1) (Cube.jointRange q M (F*w) (F*D))) U
      (allot (Cube.jointWidth q M (F*w) (F*D)) (Cube.incidence q (F*D))) y := by
  obtain ⟨S,t,p⟩ := b.finite
  obtain ⟨e,g⟩ := s S t
  have k := record_price (e:=e) p (fun x h => (g x h).2)
  have c : ∀ x, boundary ℕ (record ℕ e z x) = 0 := fun x => by rw [record_chain,a,map_zero,
    Finsupp.zero_apply]
  have v := k.relax (P:=fun x => Cube.Source q M x.2) (fun _ h => h.2)
  obtain ⟨y,h,j,b'⟩ := Cube.family v c
  refine ⟨recover ℕ A y,(recover_cycle h).trans (record_fix p (fun x m => (g x m).1)),?_⟩
  exact recover_good b' (fun x hx => named_good k x (j hx))

end FiniteOrderTools.Paths.Pos
