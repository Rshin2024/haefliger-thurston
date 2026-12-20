import HigherRealLaurentSupport
import SharpCompare

/-! Identifying the Laurent Lie algebra already used by the finite
jet bands with vectors of Laurent polynomials. -/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (B : Chart R A)

theorem unrestricted : Sharp.Region B ⊤ where
  mixed _ _ _ := Submodule.mem_top
  axes _ _ _ _ := Submodule.mem_top
  coord _ _ _ := Submodule.mem_top

abbrev Total := Sharp.Laurent (unrestricted B)
abbrev weights : WeightedCE.Grading (Total B) := Sharp.Laurent.grading (unrestricted B)

def atom (n : ℤ) : (R → A) →ₗ[ℚ] Total B :=
  (Sharp.Laurent.pure (unrestricted B) n).comp
    (LinearMap.id.codRestrict ⊤ fun _ => Submodule.mem_top)

@[elab_as_elim] lemma fields_induction {P : Total B → Prop} (x : Total B)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ n v, P (atom B n v)) : P x :=
  Sharp.Laurent.induction _ x zero add (fun n v => one n v.val)

lemma atom_lie (n m : ℤ) (x y : R → A) :
    ⁅atom B n x,atom B m y⁆ = atom B (n+m) (vfBracket B x y) :=
  Sharp.Laurent.lie_pure _ _ _ _ _

def entries : Total B →ₗ[ℚ] R → Series A :=
  Finsupp.lsum ℚ (fun n => ((term n).compLeft R).comp
    (⊤ : Submodule ℚ (R → A)).subtype)

lemma entries_atom (n : ℤ) (x : R → A) (a : R) :
    entries B (atom B n x) a = term n (x a) := by
  change Finsupp.lsum ℚ (fun k : ℤ => ((term k).compLeft R).comp
    (⊤ : Submodule ℚ (R → A)).subtype)
      (Finsupp.single n ⟨x,Submodule.mem_top⟩) a = _
  rw [Finsupp.lsum_single]
  rfl

def axisMap (a : R) : Series A →ₗ[ℚ] Total B :=
  (Finsupp.lsum ℚ (fun n => (atom B n).comp (LinearMap.single ℚ (fun _ : R => A) a))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma axisMap_term (a : R) (n : ℤ) (c : A) :
    axisMap B a (term n c) = atom B n (Pi.single a c) := by
  rw [axisMap,LinearMap.comp_apply]
  change Finsupp.lsum ℚ (fun n => (atom B n).comp
    (LinearMap.single ℚ (fun _ : R => A) a)) (Finsupp.single n c) = _
  rw [Finsupp.lsum_single]
  rfl

lemma entries_axisMap (a t : R) (p : Series A) :
    entries B (axisMap B a p) t = if t=a then p else 0 := by
  induction p using induction with
  | add p q h k => rw [map_add,map_add,Pi.add_apply,h,k];split <;> simp
  | one n c =>
    rw [axisMap_term,entries_atom]
    by_cases h : t=a <;> simp [h]

def assemble : (R → Series A) →ₗ[ℚ] Total B :=
  ∑ a, (axisMap B a).comp (LinearMap.proj a)

lemma assemble_apply (p : R → Series A) : assemble B p = ∑ a, axisMap B a (p a) := by
  simp only [assemble,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

lemma entries_assemble (p : R → Series A) : entries B (assemble B p) = p := by
  funext a
  rw [assemble_apply,map_sum,Finset.sum_apply]
  simp only [entries_axisMap,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma assemble_entries (x : Total B) : assemble B (entries B x) = x := by
  induction x using fields_induction B with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | one n v =>
    rw [assemble_apply]
    simp only [entries_atom,axisMap_term,←map_sum]
    congr 1
    funext a
    rw [Finset.sum_apply,Fintype.sum_pi_single]

lemma entries_injective : Function.Injective (entries B) :=
  Function.LeftInverse.injective (assemble_entries B)

lemma entries_lie (x y : Total B) :
    entries B ⁅x,y⁆ = vfBracket (chart B) (entries B x) (entries B y) := by
  induction x using fields_induction B with
  | zero => funext a;simp [vfBracket,act]
  | add _ _ h k => rw [add_lie,map_add,map_add,vf_lin_left,h,k]
  | one i x =>
    induction y using fields_induction B with
    | zero => funext a;simp [vfBracket,act]
    | add _ _ h k => rw [lie_add,map_add,map_add,vf_lin_right,h,k]
    | one j y =>
      funext a
      rw [atom_lie,entries_atom]
      simp only [vfBracket,act,chart,entries_atom,extend_term,term_mul,map_sub,map_sum,
        add_comm j i]

lemma assemble_lie (x y : R → Series A) :
    assemble B (vfBracket (chart B) x y) = ⁅assemble B x,assemble B y⁆ := by
  apply entries_injective B
  rw [entries_lie,entries_assemble,entries_assemble,entries_assemble]

lemma entries_lower {r : ℤ} {x : Total B} (hx : x ∈ (weights B).lower r) (a : R) :
    entries B x a ∈ lower A r := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,hn,⟨v,rfl⟩⟩ := h
    change entries B (atom B n v.val) a ∈ lower A r
    rw [entries_atom]
    exact term_lower hn _
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,Pi.add_apply];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul,Pi.smul_apply];exact Submodule.smul_mem _ _ h

lemma atom_pure (n : ℤ) (x : R → A) : atom B n x ∈ (weights B).G n :=
  ⟨⟨x,Submodule.mem_top⟩,rfl⟩

lemma axis_lower {r : ℤ} (a : R) {p : Series A} (h : p ∈ lower A r) :
    axisMap B a p ∈ (weights B).lower r := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,hn,c,rfl⟩ := h
    rw [axisMap_term]
    exact Submodule.subset_span ⟨n,hn,atom_pure _ _ _⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

lemma assemble_lower {r : ℤ} {x : R → Series A} (hx : ∀ a, x a ∈ lower A r) :
    assemble B x ∈ (weights B).lower r := by
  rw [assemble_apply]
  exact Submodule.sum_mem _ fun a _ => axis_lower B a (hx a)

end HaefligerThurston.WeightedJets
