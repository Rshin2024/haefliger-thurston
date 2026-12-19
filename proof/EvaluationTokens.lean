import EvaluationKernel
/-!
# Letters in the group of controlled transformations
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Alphabet
open Hopf
variable {ι J L M : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t r : ℝ} {m l n : ℕ}
  (P : Alphabet ι J L s m) (E : Existence ι)

lemma first_action (x : L) : operator 1 (P.gen x) = 1 := by
  have h : Close (time ι J) 1 (P.gen x) 0 :=
    fun i => first_order (A:=R ι J) (P.positive x i)
  exact (operator_close h).trans (operator_zero _ _ _)

def token (hs : s ≤ t) (hn : 1 ≤ n) (hm : n ≤ m) (x : L) : GroupAt ι J t n :=
  ⟨P.render E x,by
    have h₁ := (P.lower (hn.trans hm)).carries E x
    have h₂ := (P.lower (hn.trans hm)).inv_carries E x
    rw [(P.lower (hn.trans hm)).first_action] at h₁ h₂
    have he := (P.regular E x).enlarge hs
    exact ⟨⟨he,h₁,_,(P.lower hm).carries E x⟩,⟨he.inv,h₂,_,(P.lower hm).inv_carries E x⟩⟩⟩

lemma token_action (hs : s ≤ t) (hn : 1 ≤ n) (hm : n ≤ m) (x : L) :
    Carries n (P.token E hs hn hm x).val (operator n (P.gen x)) :=
  (P.lower hm).carries E x

lemma token_match (Q : Alphabet ι J M r l) (hs : s ≤ t) (hr : r ≤ t) (hn : 1 ≤ n)
    (hm : n ≤ m) (hl : n ≤ l) (x : L) (y : M)
    (h : Close (time ι J) n (P.gen x) (Q.gen y)) :
    Silent ((P.token E hs hn hm x)⁻¹ * Q.token E hr hn hl y) := by
  apply Silent.of_common (P.token_action E hs hn hm x)
  rw [operator_close h]
  exact Q.token_action E hr hn hl y

lemma token_lift (hs : s ≤ t) (hn : 1 ≤ n) (hm : n ≤ m) (w : FreeGroup L) :
    (FreeGroup.lift (P.token E hs hn hm) w).val = P.word E w := by
  let G := group ι J t n
  have he : G.subtype.comp (FreeGroup.lift (P.token E hs hn hm)) = P.word E := by
    apply FreeGroup.ext_hom
    intro x;rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,word,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he w

lemma token_relator {ts : Terms} (hs : s ≤ t) (hn : 1 ≤ m) (hb : BCH m ts)
    (ha : AssociativeOn ts L) {w : FreeGroup L} (hw : Exp.eval ha w = 0) :
    Silent (FreeGroup.lift (P.token E hs hn le_rfl) w) := by
  unfold Silent
  rw [P.token_lift]
  have e := P.word_carries E hb ha w
  rw [hw,map_zero,operator_zero] at e
  exact e

end HaefligerThurston.Evaluation.Alphabet
