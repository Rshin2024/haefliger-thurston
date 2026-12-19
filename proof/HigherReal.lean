import HigherRealRestrict

/-!
# A pivot-independent polynomial symbol criterion

A single split normal-order embedding, before any choice of rank, is
sufficient. In particular one does not have to choose representatives
in a saturation or prove that taking a corner quotient commutes with
homology. The projection to the lower-row symbol module, the character
exclusion on it and the ensuing rank contradiction are all proved.
-/

noncomputable section
namespace HaefligerThurston.Rank.Weyl
open Matrix Module HaefligerThurston.HigherReal

variable {R J A M : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    [CommRing A] [AddCommGroup M] [Module ℝ M]
    {r i : ℕ} (W : Weyl R J A M) (q : Pivot R J r)

def allRows (X : Matrix R R ℝ) (a : ℕ) : End ℝ M :=
  ∑ b, ∑ c, X b c • W.theta b c a

lemma allRows_extend (X : Matrix (Lower q) (Lower q) ℝ) (a : ℕ) :
    W.allRows (extendMatrix q X) a = W.combined q X a := by
  unfold allRows combined
  rw [←split_columns q.row]
  simp only [extend_upper_left,zero_smul,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [←split_columns q.row]
  simp only [extend_upper_right,extend_lower,zero_smul,Finset.sum_const_zero,
    zero_add,actionFamily]

/-- One symbol space on all rows. The linear recovery map respects
right coordinate multiplication only. No equivariance of recovery
under currents, derivatives, or the CE differential is required. -/
structure FullSymbols (i : ℕ) where
  S : Type
  [ring : CommRing S]
  [domain : IsDomain S]
  [alg : Algebra ℝ S]
  k : ℕ
  parameter : Fin i → S
  symbol : M →ₗ[ℝ] Full R J S i k
  recover : Full R J S i k →ₗ[ℝ] M
  left : ∀ v, recover (symbol v) = v
  right : ∀ t b f, recover (f * MvPolynomial.X (coordinate b,t)) =
    W.φ (W.y t b) (recover f)
  action : ∀ X e v, symbol (W.allRows X e v) =
    polynomialCurrent (fullShape J i k).std (fullShape J i k).owner parameter X e (symbol v)

attribute [local instance] FullSymbols.ring FullSymbols.alg FullSymbols.domain

variable {W}

def FullSymbols.restrict (P : W.FullSymbols i) (q : Pivot R J r) : W.Symbols q i where
  S := Full R J P.S i P.k
  k := P.k
  parameter := MvPolynomial.C ∘ P.parameter
  symbol := (projectLinear q).comp P.symbol
  detect := detect q W P.symbol P.recover P.left P.right
  action X e v := by
    rw [←allRows_extend,LinearMap.comp_apply,P.action]
    exact project_current q P.parameter X e (P.symbol v)

/-- The raw split polynomial representation implies exactness in the
full range of the dimension inequality, including zero exterior degree. -/
theorem exact_of_full_symbols (h : Fintype.card J + i < Fintype.card R)
    (P : W.FullSymbols i) : W.Z ≤ W.B :=
  W.exact_of_symbols h (fun _ q => ⟨P.restrict q⟩)

end HaefligerThurston.Rank.Weyl
