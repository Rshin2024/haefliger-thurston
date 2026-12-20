import Peak.MGroup
import FiniteCritical.WordTravel

/-!
# Conjugating a family of bar classes

A global change of coordinates preserves a nonboundary test on the full
compactly supported group. Its own support can be arbitrary.
-/
noncomputable section
namespace Peak.M
open Equiv Metric
variable {d : Shape} {p : ℕ}

def conjugate (A f : D d) : D d := A * f * A⁻¹

lemma conjugate_mul (A f g : D d) :
    conjugate A (f * g) = conjugate A f * conjugate A g := by
  unfold conjugate
  group

lemma conjugate_inv (A f : D d) :
    conjugate A f⁻¹ = (conjugate A f)⁻¹ := by
  unfold conjugate
  group

lemma conjugate_back (A f : D d) :
    conjugate A⁻¹ (conjugate A f) = f := by
  unfold conjugate
  group

lemma conjugate_ctrl {A : D d} (hA : ContDiff ℝ (d.d+1 : ℕ) (A : E d → E d))
    (hB : ContDiff ℝ (d.d+1 : ℕ) (A.symm : E d → E d)) {C : ℝ} {f : D d}
    (h : ctrl C f) : ∃ N, ctrl N (conjugate A f) := by
  obtain ⟨R,hR⟩ := ((isCompact_closedBall (0:E d) C).image hA.continuous).isBounded.subset_closedBall 0
  exact G.has_ctrl _ ⟨R,(Critical.Word.conj_supported h.1.supp A).mono hR⟩
    ((hA.comp h.1.regular).comp hB) (hA.comp (h.1.back.comp hB))

lemma conjugate_disjoint (A : D d) {f g : D d} (h : ∀ x, f x = x ∨ g x = x)
    (x : E d) : conjugate A f x = x ∨ conjugate A g x = x := by
  rcases h (A.symm x) with he|he
  · exact Or.inl ((congrArg A he).trans (A.apply_symm_apply x))
  · exact Or.inr ((congrArg A he).trans (A.apply_symm_apply x))

lemma conjugate_face (A : D d) (j : Fin (p+2)) (a : Fin (p+1) → D d) :
    conjugate A ∘ face j a = face j (conjugate A ∘ a) := by
  funext i
  simp only [Function.comp_apply,face]
  split_ifs <;> first | rfl | exact conjugate_mul _ _ _

lemma conjugate_bd (A : D d) (a : Fin (p+1) → D d) :
    Finsupp.mapDomain (fun b : Fin p → D d => conjugate A ∘ b) (bd a) =
      bd (conjugate A ∘ a) := by
  simp only [bd,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,conjugate_face]

lemma conjugate_torus (A : D d) (a : Fin p → D d) :
    Finsupp.mapDomain (fun b : Fin p → D d => conjugate A ∘ b) (torus a) =
      torus (conjugate A ∘ a) := by
  simp only [torus,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,Function.comp_assoc]

end Peak.M
