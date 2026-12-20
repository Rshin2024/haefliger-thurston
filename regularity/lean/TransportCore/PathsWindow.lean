import TransportCore.PathsCoefficient

/-!
# Local finiteness of the expansion

These hypotheses match the two identities in the time telescope.
The expansion preserves the exact time window and proves the
boundary there on every finite partial sum.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ}

def Window (lev : I → ℕ) (u : ℕ → I →₀ M) :=
  ∀ n m, n ≤ m → ∀ i, lev i < n → u n i = u m i

def limit (lev : I → ℕ) (u : ℕ → I →₀ M) (i : I) := u (lev i+1) i

lemma Window.limit_eq {lev : I → ℕ} {u : ℕ → I →₀ M} (s : Window lev u)
    {n : ℕ} (i : I) (hi : lev i < n) : limit lev u i = u n i :=
  s _ _ hi i (Nat.lt_succ_self _)

lemma Window.local_finite {lev : I → ℕ} {u : ℕ → I →₀ M} (s : Window lev u) (n : ℕ) :
    {i | lev i < n ∧ limit lev u i ≠ 0}.Finite := by
  apply (u n).support.finite_toSet.subset
  rintro i ⟨hi,e⟩
  rw [s.limit_eq i hi] at e
  exact mem_support_iff.mpr e

structure Filling (lev : I → ℕ) (S : AddSubgroup (I →₀ M)) (d : (I →₀ M) →+ I →₀ M)
    (u : ℕ → I →₀ M) (z : I →₀ M) : Prop where
  degree : ∀ n, u n ∈ S
  stable : Window lev u
  edge : ∀ n i, lev i < n → d (u n) i = z i

def source (lev : I → ℕ) (p : Key I K) := lev p.1

namespace Alphabet
variable (E : Alphabet L K) (X : Matrix L h) (W : Left L M)
  {lev : I → ℕ} {u : ℕ → I →₀ M} {keep : I → Prop} {q : ℕ}

lemma paths_window (s : Window lev u) : Window (source lev) (fun n => E.paths X (u n)) := by
  intro n m e p hp
  rw [E.paths_apply,E.paths_apply,s n m e p.1 hp]

theorem paths_filling (v : Visible X keep) {z : I →₀ M}
    (f : Filling lev (W.totalGrade h q) (W.run X) u z) :
    Filling (source lev) (W.totalGrade E.wt q) (E.boundary W keep)
      (fun n => E.paths X (u n)) (E.paths X z) := by
  refine ⟨fun n => E.paths_grade X W (f.degree n),E.paths_window X f.stable,?_⟩
  intro n p hp
  rw [E.chain_map X W v,E.paths_apply,E.paths_apply,f.edge _ p.1 hp]

theorem root_filling (v : Visible X keep) {j : I} (hj : h j = 0) {z : M}
    (f : Filling lev (W.totalGrade h q) (W.run X) u (single j z)) :
    Filling (source lev) (W.totalGrade E.wt q) (E.boundary W keep)
      (fun n => E.paths X (u n)) (root K j z) := by
  rw [← E.initial X j hj]; exact E.paths_filling X W v f

end Alphabet
end FiniteOrderTools.Paths
