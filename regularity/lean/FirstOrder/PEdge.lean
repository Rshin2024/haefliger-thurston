import FirstOrder.PPartition
import FirstOrder.PEdgeEval

/-! The degree-one boundary is a finite sum of differences of reindexed families.
A loop is harmless even if infinitely many loops share an endpoint. -/
namespace HTFirst.Horizontal
open FiniteOrderTools.Assembly

theorem edge_split {T G : Type} [AddCommGroup G] (D : Horizontal T)
    {E : Set T} {s t : T → T}
    (edges : ∀ e ∈ E, D.deg e = 1 ∧
      D.row e = Finsupp.single (t e) 1 - Finsupp.single (s e) 1)
    (outside : ∀ e ∉ E, D.deg e = 1 → D.row e = 0) (x : T → G) :
    ∃ k : ℕ, ∃ U : Fin k → Set T,
      (∀ c, Set.InjOn s (U c) ∧ Set.InjOn t (U c)) ∧
      D.gather (clip {e | D.deg e = 1} x) =
        ∑ c, (Function.extend (fun e : ↥(U c) => t e) (fun e => x e) 0 -
              Function.extend (fun e : ↥(U c) => s e) (fun e => x e) 0) := by
  classical
  obtain ⟨k,c,hc⟩ := D.edge_partition edges
  let U : Fin k → Set T := fun i => {e | e ∈ E ∧ t e ≠ s e ∧ c e = i}
  refine ⟨k,U,hc,?_⟩
  have sum (e : T) (he : D.row e ≠ 0) :
      clip {u | D.deg u = 1} x e = (∑ i, clip (U i) x) e := by
    rw [Finset.sum_apply, Finset.sum_eq_single (c e)]
    · by_cases h : D.deg e = 1
      · have hE : e ∈ E := by by_contra hn; exact he (outside e hn h)
        have hn : t e ≠ s e := by
          intro eq
          apply he
          rw [(edges e hE).2,eq,sub_self]
        simp [clip_apply,U,h,hE,hn]
      · have hn : e ∉ E := fun hE => h (edges e hE).1
        simp [clip_apply,U,h,hn]
    · intro i _ hi
      simp [clip_apply,U,Ne.symm hi]
    · simp
  refine Eq.trans (b := D.gather (∑ i, clip (U i) x)) ?_ ?_
  · funext u
    rw [gather_apply,gather_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : D.row e = 0
    · simp [he]
    rw [sum e he]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact D.edge_eval (fun e he => (edges e he.1).2) (fun _ he => he.2.1)
    (hc i).1 (hc i).2 x

end HTFirst.Horizontal
