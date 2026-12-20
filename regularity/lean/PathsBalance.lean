import PathsEndsBatch

/-!
# Signed cancellation for simultaneous homology classes

A single finite partition by membership in the source sets suffices.
Neither the set of positions nor the widths within it need be finite,
and the conclusion uses only finitely many homology classes.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)
open Assembly

variable {G : Type} [AddCommGroup G]

lemma balance {K : Type} [Fintype K]
    (M : AdditiveFamily U G) (T : Set U) (S : K → Set U) (n : K → ℤ)
    (h : ∀ i∈T, (∑ k, if i∈S k then n k else 0)=0) :
    (∑ k, n k • M.value (T ∩ S k))=0 := by
  let c : U → K → Bool := fun i k => decide (i∈S k)
  have point (k : K) (a : K → Bool) :
      n k • M.value ((T ∩ S k) ∩ Assembly.fiber c a) =
        (if a k then n k else 0) • M.value (T ∩ Assembly.fiber c a) := by
    by_cases e : a k
    · have p : (T ∩ S k) ∩ Assembly.fiber c a = T ∩ Assembly.fiber c a := by
        ext i
        constructor
        · exact fun z => ⟨z.1.1,z.2⟩
        intro z
        have f : c i=a := z.2
        have g : c i k=true := (congrFun f k).trans e
        exact ⟨⟨z.1,of_decide_eq_true g⟩,z.2⟩
      rw [p,ite_eq_left e]
    have p : (T ∩ S k) ∩ Assembly.fiber c a = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro i ⟨⟨_,v⟩,f⟩
      exact e ((congrFun (show c i=a from f) k).symm.trans (decide_eq_true v))
    rw [p,M.empty,smul_zero,ite_eq_right e,zero_smul]
  have part (k : K) :
      n k • M.value (T ∩ S k) =
        ∑ a : K → Bool, (if a k then n k else 0) • M.value (T ∩ Assembly.fiber c a) := by
    rw [M.partition c,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => point _ _)
  simp_rw [part]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_smul]
  by_cases t : (T ∩ Assembly.fiber c a).Nonempty
  · obtain ⟨i,hi,g⟩ := t
    have p : (∑ k, if a k then n k else 0)=0 := by
      rw [←show c i=a from g]
      simpa only [c,decide_eq_true_eq] using h i hi
    rw [p,zero_smul]
  rw [Set.not_nonempty_iff_eq_empty.mp t,M.empty,smul_zero]

def clearEdges := {d : B.Station | B.height d=1 ∧ B.flags d=[]}

theorem matching_cancellation [Fintype (Color ι Q.d m)]
    (M : AdditiveFamily B.Station G) {S : Set B.Station} (h : S ⊆ B.clearEdges) :
    (∑ j, signed j • M.value (S ∩ Set.range (B.fromLane j)))=0 :=
  balance M S _ _ (fun _ hd => B.color_sum (h hd).1 (h hd).2)

end HaefligerThurston.Paths.Batch
