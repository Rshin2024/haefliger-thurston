import Disproof.MBaire
import Disproof.MSplice
import Disproof.MTransfer
import Disproof.MSubseq
import Disproof.MEval
import Mathlib.Data.Countable.Basic

/-!
# From sequence detection to an ordinary nontorsion two-bar cycle

A countable cover fixes the number of triples, their integer coefficients,
a positive multiplier and one common analytic bound. No continuous choice
of diffeomorphisms in the triples is needed.
-/
noncomputable section
namespace HTNegative.M
variable {δ : ℝ}

/-- Complete one prefix with any requested probe and a long empty gap. -/
private theorem find_tracks (Z : Batch δ)
    (h : ∀ a : Code, Torsion (Z.A.patch a) (Z.B.patch a)) :
    ∃ (a : Code) (N : ℕ) (c : ℕ → Code) (k : ℕ) (w : Fin k → ℤ) (m C : ℕ),
      0 < m ∧ Tracks a N c ∧
      ∀ n, Shape k w m C (Z.A.patch (c n)) (Z.B.patch (c n)) := by
  let X := Σ k : ℕ, (Fin k → ℤ) × ℕ × ℕ
  let P : X → Code → Prop := fun i a =>
    0 < i.2.2.1 ∧
      Shape i.1 i.2.1 i.2.2.1 i.2.2.2 (Z.A.patch a) (Z.B.patch a)
  have covers : ∀ a, ∃ i, P i a := by
    intro a
    obtain ⟨k,w,m,C,hm,hb⟩ := h a
    exact ⟨⟨k,w,m,C⟩,hm,hb⟩
  obtain ⟨i,a,N,hi⟩ := dense_shape P covers
  have get (n : ℕ) := hi (probe a N n) (N+n+1) (by
    intro j hj
    simp [probe,hj])
  choose c hc hp using get
  exact ⟨a,N,c,i.1,i.2.1,i.2.2.1,i.2.2.2,(hp 0).1,hc,fun n => (hp n).2⟩


/-- A bounded pattern of fillings would survive on a subsequence which
still has the prescribed correlations and nonzero detection. -/
private theorem refute_batch (Z : Batch δ) (det : CDetect)
    (h : ∀ a : Code, Torsion (Z.A.patch a) (Z.B.patch a)) : False := by
  obtain ⟨a,N,c,k,w,m,C,hm,hc,hb⟩ := find_tracks Z h
  let F : Maps := fun n => Z.A.patch (c n)
  let G : Maps := fun n => Z.B.patch (c n)
  obtain ⟨p,r,ε,hF⟩ := Z.A.split hc
  obtain ⟨q,s,η,hG⟩ := Z.B.split hc
  obtain ⟨φ,hφ,A,B,D',hu,he⟩ := transfer (F:=F) (G:=G) hb
  obtain ⟨ω,hω,hne⟩ := det (F ∘ φ) (G ∘ φ) (Z.A.f N ∘ φ) (Z.B.f N ∘ φ)
    p q (r ∘ φ) (s ∘ φ) (ε ∘ φ) (η ∘ φ) (Z.u N ∘ φ) (Z.v N ∘ φ)
    (head_sub hF hφ) (head_sub hG hφ) (fun n => Z.separated (c (φ n)))
    (waves_subseq (Z.waves N) hφ) (near_subseq (Z.near N) hφ)
  exact obstruction hm w _ _ ω hω hne A B D' hu he

theorem strong (gen : Generator) (det : CDetect) : Strong := by
  intro δ hδ
  obtain ⟨Z⟩ := batch gen δ hδ
  by_contra bad
  apply refute_batch Z det
  intro a
  by_contra ht
  exact bad ⟨Z.A.patch a,Z.B.patch a,Z.A.small a,Z.B.small a,Z.separated a,ht⟩

theorem conclusion_of_strong (h : Strong) : Conclusion := by
  intro δ hδ
  obtain ⟨f,g,hf,hg,hs,ht⟩ := h δ hδ
  exact ⟨f,g,hf,hg,hs,fun hb => ht (bounds_torsion hb)⟩

theorem conclusion (gen : Generator) (det : CDetect) : Conclusion :=
  conclusion_of_strong (strong gen det)

#print axioms strong
#print axioms conclusion
end HTNegative.M
