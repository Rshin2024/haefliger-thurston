import HigherRealFamilies

/-!
# Rank obstruction for the explicit homogeneous polynomial model

The data here concern only normal-form coefficients. There are no
hypotheses on matrix representations, inner products, annihilators,
character exclusions, current interpolation, ranks of cycles or their
classes after saturation.
-/

noncomputable section
namespace HaefligerThurston.Rank.Weyl
open Matrix Module MvPolynomial
open HaefligerThurston.HigherReal
open HaefligerThurston.Interpolation hiding Other

variable {R J A M : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    [CommRing A] [AddCommGroup M] [Module ℝ M]
    {r i : ℕ} (W : Weyl R J A M) (q : Pivot R J r)

lemma card_other (p : Fin r ↪ J) :
    r + Fintype.card (Other p) = Fintype.card J := by
  have e := split_columns p (fun _ => (1:ℤ))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at e
  exact_mod_cast e

lemma lower_bound (h : Fintype.card J + i < Fintype.card R) :
    Fintype.card (Other q.col) + Fintype.card (Fin i) < Fintype.card (Lower q) := by
  have e := card_other q.col
  have e' := card_other q.row
  rw [Fintype.card_fin]
  unfold Lower
  omega

lemma combined_single (a b : Lower q) (e : ℕ) :
    W.combined q (Matrix.single a b (1:ℝ)) e = W.actionFamily q (a,b,e) := by
  simp [combined,Matrix.single_apply,ite_smul,ite_and]

/-- One component is one monomial-degree profile. An arbitrary lift to
ordered words is allowed. Two lifts are compared only by their polynomial
values, so a fixed matrix of symmetrization coefficients is unnecessary. -/
structure Polynomials (i : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra ℝ S]
  parameter : Fin i → S
  K : Type
  degree : K → ℕ
  duals : K → ℕ
  col : ∀ k, Fin (degree k) → Label (Other q.col) (Fin i) (Fin (duals k))
  coeff : ∀ k, M →ₗ[ℝ] ((Fin (degree k) → Lower q) → S)
  finite : ∀ v ∈ W.Z, ∃ s : Finset K, ∀ k ∉ s,
    (profile (col k)).vanishes (coeff k v)
  detect : ∀ v, (∀ k, (profile (col k)).vanishes (coeff k v)) →
    v ∈ discarded (W.C q)
  action : ∀ k X e v, (profile (col k)).vanishes
    (coeff k (W.combined q X e v) -
      (profile (col k)).arrayCurrent parameter X e *ᵥ coeff k v)

attribute [local instance] Polynomials.ring Polynomials.alg

namespace Polynomials
variable {W q} (P : W.Polynomials q i)

abbrev rep (k : P.K) := profile (P.col k)

def coordinates (k : P.K) :
    M →ₗ[ℝ] ((P.rep k).Idx (Lower q) → P.S) :=
  ((P.rep k).coords).comp (P.coeff k)

lemma zero_iff (k : P.K) (v : M) :
    P.coordinates k v = 0 ↔ (P.rep k).vanishes (P.coeff k v) :=
  (P.rep k).coords_zero _

lemma matrix_action (k : P.K) (X : Matrix (Lower q) (Lower q) ℝ) (e : ℕ) (v : M) :
    P.coordinates k (W.combined q X e v) =
    (aeval P.parameter).mapMatrix (current (family (P.rep k).slots) X e) *ᵥ P.coordinates k v := by
  have h := ((P.rep k).coords_zero _).mpr (P.action k X e v)
  rw [map_sub,sub_eq_zero,Profile.equivariant] at h
  exact h

lemma keep (k : P.K) (j : Lower q × Lower q × ℕ) :
    Stable (W.actionFamily q j) (LinearMap.ker (P.coordinates k)) := by
  obtain ⟨a,b,e⟩ := j
  rw [←combined_single]
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [matrix_action,hv,mulVec_zero]

lemma kill (h : Fintype.card J + i < Fintype.card R) (k : P.K) :
    ∃ u, WordPair (W.actionFamily q) (character q) u 1 ∧
      ∀ v, u v ∈ LinearMap.ker (P.coordinates k) := by
  have hn : (P.rep k).Narrow (Lower q) := narrow _ (lower_bound q h)
  exact annihilate (W.actionFamily q) (character q) (P.coordinates k) P.parameter
    (P.rep k).slots (r:ℝ) ((P.rep k).separate_currents hn _ (Nat.cast_nonneg _))
    (fun X e => ⟨W.combined q X e,W.combined_character q X e,P.matrix_action k X e⟩)

theorem separate (P : W.Polynomials q i) (h : Fintype.card J + i < Fintype.card R)
    (v : M) (hv : v ∈ W.Z) :
    ∃ u, WordPair (W.actionFamily q) (character q) u 1 ∧ u v ∈ discarded (W.C q) := by
  obtain ⟨s,hs⟩ := P.finite v hv
  obtain ⟨u,hu,hk⟩ := simultaneous (fun k => LinearMap.ker (P.coordinates k))
    P.keep (P.kill h) v ⟨s,fun k hks => (P.zero_iff k v).mpr (hs k hks)⟩
  exact ⟨u,hu,P.detect _ (fun k => (P.zero_iff k _).mp (hk k))⟩

end Polynomials

/-- The strict column count is exactly i+p ≤ n because J counts the
remaining p-1 Weyl copies. This conclusion does not use Weyl.Model. -/
theorem exact_of_polynomials (h : Fintype.card J + i < Fintype.card R)
    (models : ∀ (s : ℕ) (p : Pivot R J s), Nonempty (W.Polynomials p i)) :
    W.Z ≤ W.B := by
  by_contra hn
  obtain ⟨s,p,v,hv,hout,e⟩ := W.force hn
  obtain ⟨P⟩ := models s p
  obtain ⟨u,hu,hkill⟩ := P.separate h v hv
  have he := (hu.eigen (K:=W.K p) (fun t => W.keep_theta p t.1 t.2.1 t.2.2) e).2
  rw [one_smul] at he
  exact hout (((W.K p).sub_mem_iff_right (W.coord_included p hkill)).mp he)

end HaefligerThurston.Rank.Weyl
