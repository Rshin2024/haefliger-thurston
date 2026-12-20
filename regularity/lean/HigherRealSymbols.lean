import HigherRealCETransfer
import HigherRealPin

/-!
# The actual ordered polynomial symbol embedding

Each moving field gets its own parameter and two columns of variables.
The remaining columns are the Weyl coordinates, derivative symbols and
constant-direction markers. Substitution into the tensor product pulls
every group of variables back to its own factor.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial HigherReal

abbrev DualLabels (J : Type) := J ⊕ Option J
abbrev CoeffVar (R J : Type) := (J ⊕ DualLabels J) × R
abbrev Coeff (R J A : Type) [CommRing A] := MvPolynomial (CoeffVar R J) A
abbrev Params (A : Type) [CommRing A] (i : ℕ) := MvPolynomial (Fin i) A
abbrev Symbols (R J A : Type) [CommRing A] (i k : ℕ) := Full R J (Params A i) i k

variable {R J A : Type} [CommRing A] {i k : ℕ} (μ : DualLabels J ≃ Fin k)

def y (c : J) (a : R) : CoeffVar R J := (.inl c,a)
def u (c : J) (a : R) : CoeffVar R J := (.inr (.inl c),a)
def m (c : Option J) (a : R) : CoeffVar R J := (.inr (.inr c),a)

namespace Symbols

def baseLabel : J ⊕ DualLabels J → FullLabel J i k
  | .inl b => .inl (.inl b)
  | .inr b => .inr (.inl (μ b))

def base : Coeff R J A →ₐ[A] Symbols R J A i k :=
  aeval fun x => X (baseLabel μ x.1,x.2)

def place (j : Fin i) : Option R ⊕ R → Symbols R J A i k
  | .inl none => C (X j)
  | .inl (some a) => X (.inl (.inr j),a)
  | .inr a => X (.inr (.inr j),a)

def field (j : Fin i) : FieldPoly R A →ₐ[A] Symbols R J A i k := aeval (place j)

abbrev Tensor (R J A : Type) [CommRing A] (i : ℕ) :=
  CE.Joint A (FieldPoly R A) (Coeff R J A) i

def intoField (j : Fin i) : FieldPoly R A →ₐ[A] Tensor R J A i := CE.put j
def intoBase : Coeff R J A →ₐ[A] Tensor R J A i := CE.store

def toTensor : FullLabel J i k × R → Tensor R J A i
  | (.inl (.inl c),a) => intoBase (R:=R) (J:=J) (A:=A) (i:=i) (X (y c a))
  | (.inl (.inr j),a) => intoField (J:=J) (R:=R) (A:=A) j (X (.inl (some a)))
  | (.inr (.inl c),a) => intoBase (R:=R) (J:=J) (A:=A) (i:=i) (X (.inr (μ.symm c),a))
  | (.inr (.inr j),a) => intoField (J:=J) (R:=R) (A:=A) j (X (.inr a))

def takeParams : Params A i →ₐ[A] Tensor R J A i :=
  aeval fun j => intoField (R:=R) (J:=J) (A:=A) j (X (.inl none))

def pull : Symbols R J A i k →ₐ[A] Tensor R J A i where
  toRingHom := eval₂Hom (takeParams (R:=R) (J:=J) (A:=A) (i:=i)).toRingHom (toTensor μ)
  commutes' x := by
    rw [IsScalarTower.algebraMap_apply A (Params A i) (Symbols R J A i k),
      MvPolynomial.algebraMap_eq]
    exact (eval₂Hom_C (takeParams (R:=R) (J:=J) (A:=A) (i:=i)).toRingHom (toTensor μ) _).trans
      (AlgHom.commutes takeParams _)

lemma pull_C (p : Params A i) :
    pull μ (R:=R) (A:=A) (i:=i) (C p) = takeParams (R:=R) (J:=J) (A:=A) p := eval₂Hom_C _ _ _

lemma pull_X (x : FullLabel J i k × R) :
    pull μ (A:=A) (X x) = toTensor μ x := eval₂Hom_X' _ _ _

lemma pull_field (j : Fin i) (p : FieldPoly R A) :
    pull μ (R:=R) (A:=A) (i:=i) (field j p) = intoField (J:=J) (R:=R) (A:=A) j p := by
  have e : (pull μ (R:=R) (A:=A) (i:=i)).comp (field j) = intoField (R:=R) (A:=A) (J:=J) j := by
    ext x
    rcases x with ((_|a)|a)
    · simp only [AlgHom.comp_apply,field,aeval_X,place,pull_C,takeParams]
    · simp only [AlgHom.comp_apply,field,aeval_X,place,pull_X,toTensor]
    · simp only [AlgHom.comp_apply,field,aeval_X,place,pull_X,toTensor]
  exact DFunLike.congr_fun e p

lemma pull_base (p : Coeff R J A) :
    pull μ (R:=R) (A:=A) (i:=i) (base μ (A:=A) p) = intoBase (R:=R) (J:=J) (A:=A) (i:=i) p := by
  have e : (pull μ (R:=R) (A:=A) (i:=i)).comp (base μ) = intoBase (R:=R) (A:=A) (J:=J) := by
    ext ⟨c,a⟩
    cases c <;> simp [base,baseLabel,pull_X,toTensor,y]
  exact DFunLike.congr_fun e p

variable [Fintype R] [DecidableEq R] (t : Aˣ)

def moving (j : Fin i) : K R (t:A) →ₗ[A] Symbols R J A i k :=
  (field j).toLinearMap.comp (mark (t:A))

def unpack : Symbols R J A i k →ₗ[A] CE.Chains A (K R (t:A)) (Coeff R J A) :=
  CE.decode (pull μ) (unmark t) LinearMap.id

lemma unpack_ordered (f : Fin i → K R (t:A)) (v : Coeff R J A) :
    unpack μ (R:=R) (i:=i) t (CE.ordered (moving (R:=R) (J:=J) (i:=i) (k:=k) t) (base μ (R:=R) (A:=A) (i:=i)).toLinearMap f v) = CE.pure A f v :=
  CE.decode_ordered (pull μ (R:=R) (A:=A) (i:=i)) (moving (R:=R) (J:=J) (i:=i) (k:=k) t) (base μ (R:=R) (A:=A) (i:=i)).toLinearMap
    (mark (t:A)) LinearMap.id (unmark t) LinearMap.id
    (unmark_mark t) (fun _ => rfl) (fun j x => pull_field μ j (mark (t:A) x))
    (fun w => pull_base μ w) f v

theorem embedding [Algebra ℚ A] {v w : CE.Chains A (K R (t:A)) (Coeff R J A)}
    (hv : v ∈ CE.grade A (K R (t:A)) (Coeff R J A) i)
    (hw : w ∈ CE.grade A (K R (t:A)) (Coeff R J A) i)
    (h : CE.encode (moving (R:=R) (J:=J) (i:=i) (k:=k) t) (base μ (R:=R) (A:=A) (i:=i)).toLinearMap v =
         CE.encode (moving (R:=R) (J:=J) (i:=i) (k:=k) t) (base μ (R:=R) (A:=A) (i:=i)).toLinearMap w) : v = w :=
  CE.encode_inj (A:=A) (L:=K R (t:A)) (V:=Coeff R J A) (P:=Symbols R J A i k) (moving (R:=R) (J:=J) (i:=i) (k:=k) t) (base μ (R:=R) (A:=A) (i:=i)).toLinearMap (unpack μ (R:=R) (i:=i) t) (unpack_ordered μ (R:=R) (i:=i) t) hv hw h

end Symbols
end HaefligerThurston.Pinned
