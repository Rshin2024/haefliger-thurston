import TransportCore.PathsSupport

/-!
# Coefficients in a path expansion

Each path coefficient is an integer multiple of the one input
coefficient at its source. In particular every specified subgroup
of coefficients at the source is preserved, without any loss.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

variable {I K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ}

lemma post_apply (f : M →+ V) (x : Chain I K M) (p : Key I K) :
    post I K f x p = f (x p) := by
  apply each_eq ((Finsupp.applyAddHom p).comp (post I K f)) (f.comp (Finsupp.applyAddHom p))
  intro q _
  change post I K f (single q (x q)) p = f ((single q (x q)) p)
  rw [post_single]
  by_cases e : p=q
  · subst q;rw [single_eq_same,single_eq_same]
  · rw [single_eq_of_ne e,single_eq_of_ne e,map_zero]

def scale (x : M) : ℤ →+ M where
  toFun m := m • x
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

namespace Alphabet
variable (E : Alphabet L K) (X : Matrix L h) (W : Left L M)

def number (p : Key I K) : ℤ := E.expand X p.1 (1:ℤ) p

lemma expand_apply (i : I) (z : M) (p : Key I K) :
    E.expand X i z p = E.expand X i (1:ℤ) p • z := by
  have u := E.expand_post X (scale z) i (1:ℤ)
  rw [show scale z 1 = z from one_smul ℤ z] at u
  rw [← u,post_apply];rfl

lemma paths_apply (v : I →₀ M) (p : Key I K) :
    E.paths X v p = E.number X p • v p.1 := by
  refine each_eq (v:=v) ((Finsupp.applyAddHom p).comp (E.paths X))
    ((E.number X p : ℤ) • (Finsupp.applyAddHom p.1)) ?_
  intro i _
  change E.paths X (single i (v i)) p = E.number X p • (single i (v i)) p.1
  rw [E.paths_single,E.expand_apply]
  by_cases e : p.1=i
  · subst i;rw [single_eq_same];rfl
  · have a : E.expand X i (1:ℤ) p = 0 := by
      by_contra k
      exact e (E.expand_trace X i _ p (mem_support_iff.mpr k)).1
    rw [single_eq_of_ne e,a,zero_smul,smul_zero]

lemma paths_preserve (P : I → AddSubgroup M) (v : I →₀ M) (hv : ∀ i, v i ∈ P i)
    (p : Key I K) : E.paths X v p ∈ P p.1 := by
  rw [E.paths_apply]; exact AddSubgroup.zsmul_mem _ (hv _) _

lemma paths_grade {n : ℕ} {v : I →₀ M} (hv : v ∈ W.totalGrade h n) :
    E.paths X v ∈ W.totalGrade E.wt n := by
  intro p
  by_cases e : p ∈ (E.paths X v).support
  · obtain ⟨u,t⟩ := E.paths_trace X v p e
    obtain ⟨le,d⟩ := W.entry hv p.1 u
    rw [Left.slot,t.wt,ite_eq_left le,E.paths_apply]
    exact AddSubgroup.zsmul_mem _ d _
  rw [notMem_support_iff.mp e];exact AddSubgroup.zero_mem _

lemma paths_length {n : ℕ} {v : I →₀ M} (hv : v ∈ W.totalGrade h n) {p : Key I K}
    (hp : p ∈ (E.paths X v).support) : p.2.length ≤ n :=
  le_trans (E.length_le_wt p) (W.entry (E.paths_grade X W hv) p hp).1

end Alphabet
end FiniteOrderTools.Paths
