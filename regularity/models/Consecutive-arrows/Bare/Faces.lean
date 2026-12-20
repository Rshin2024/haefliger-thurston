import Bare.Question
import Audit.Comparison

/-! # Checking the face rules on every simplex -/
noncomputable section
namespace StandardGerms
open RegularityProfile.Audit
open scoped Topology
variable {n k : ℕ}

theorem germ_rule [s : RegularityProfile.Regularity] (j : V (k+1)) (u : Chain s.val n (k+1)) (v : Chain s.val n k) :
    germFace j u v ↔ v = stringFace n k j u := by
  constructor
  · rintro ⟨hv,ha⟩
    apply Subtype.ext
    refine Prod.ext (funext hv) (funext fun i => ?_)
    refine Eq.trans ?_ (stringFace_arrow u j i).symm
    specialize ha i
    split_ifs at ha ⊢ with h h'
    · exact ha
    · exact ha
    · exact (compG_eq ha).symm
  · rintro rfl
    refine ⟨fun _ => rfl,fun i => ?_⟩
    erw [stringFace_arrow u j i]
    split_ifs
    · rfl
    · rfl
    · exact compG_sound ((u.property i.castSucc).2.trans (u.property i.succ).1.symm)

theorem linear_rule (j : V (k+1)) (u : Fin (k+1) → LinearGroup n) (v : Fin k → LinearGroup n) :
    linearFace j u v ↔ v = linearStringFace n k j u := by
  apply Iff.intro
  · intro h
    exact funext fun i => (h i).trans (linearStringFace_arrow u j i).symm
  · rintro rfl
    exact linearStringFace_arrow u j

theorem same_faces {X : ℕ → Type}
    (f : ∀ k, V (k+1) → X (k+1) → X k → Prop)
    (d : ∀ k, V (k+1) → X (k+1) → X k)
    (e : ∀ k j u v, f k j u v ↔ v = d k j u) :
    Glue f = RegularityProfile.Face d := by
  funext a b
  apply propext
  constructor
  · intro h
    cases h with
    | step j t u v hv =>
      have h := (e _ j u v).mp hv
      subst v
      exact .glue j t u
  · intro h
    cases h with
    | glue j t u => exact .step j t u _ ((e _ _ _ _).mpr rfl)

def quotientChange {X : Type} [TopologicalSpace X] {f d : X → X → Prop} (e : f = d) :
    Quot f ≃ₜ Quot d := by
  subst d
  exact Homeomorph.refl _

theorem quotientChange_cell {X : Type} [TopologicalSpace X] {f d : X → X → Prop}
    (e : f = d) (a : X) : quotientChange e (Quot.mk _ a) = Quot.mk _ a := by
  subst d
  rfl

def germChange [s : RegularityProfile.Regularity] (n : ℕ) : BGerms s.val n ≃ₜ BGermString n :=
  quotientChange (same_faces (fun _ => germFace) (stringFace n) (fun _ => germ_rule))

def linearChange (n : ℕ) : BGL n ≃ₜ BLinearString n :=
  quotientChange (same_faces (fun _ => linearFace) (linearStringFace n) (fun _ => linear_rule))

end StandardGerms
