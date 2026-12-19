import PrefixGradedError
/-!
# Time-one pullback and displacement expansions for the actual family

The remainder uses only the finite polynomial bounds. The underlying
trajectories exist globally, uniformly in space for each fixed input.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a n : ℕ} {s : Parameters P ι N}
  {U W : V P ι} {f : Poly P ι}

namespace Vector
variable (u : Vector s 1 U)

def flow (u : Vector s 1 U) (p : P) :
    Evaluation.Flow (s.t p) ((evaluate s p).hom ∘ U) where
  map := wind (active s U p)
  regular := (u.active_regular p).joint
  start := (u.active_regular p).initial
  velocity t x := by
    rw [neg_smul]
    exact (u.active_regular p).velocity t x

include u

lemma pull (n : ℕ) (hf : Good s n (Evaluation.op (formal P ι) U a f)) :
    Within s a (fun p x => read s f p (omega (active s U p) x))
      (read s (Evaluation.taylor (formal P ι) X a U f)) := by
  obtain ⟨B,hB,h⟩ := hf.bound
  refine ⟨B,hB,fun p x => ?_⟩
  have he := (u.flow p).taylor_bound a [] x ((evaluate s p).hom f) (B p)
    (fun t _ => ?_)
  · dsimp only;rw [read_taylor,read]
    rw [abs_of_pos (s.pos p)] at he
    exact he
  · have e := h p ((u.flow p).map t x)
    rw [read_op] at e
    exact e

lemma coordinate (n : ℕ) (i : ι) :
    Within s (n+2) (fun p x => omega (active s U p) x i)
      (fun p x => x i + s.t p * read s (delta n U i) p x) := by
  have he : Good s (n+2) (Evaluation.op (formal P ι) U (n+2) ((formal P ι).coord i)) := by
    rw [Evaluation.op_succ_right,act_coord]
    exact u.op (u i) (n+1)
  have h := u.pull _ he
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,fun p x => ?_⟩
  have e := hb p x
  dsimp only at e;rw [read_displacement,read,(evaluate s p).coord] at e
  exact e

lemma composition (w : Vector s 1 W) (n : ℕ) (i : ι) :
    Within s (n+2) (fun p x => omega (active s U p) (omega (active s W p) x) i)
      (fun p x => x i + s.t p * read s (combinedMove n U W i) p x) := by
  have e := (u.coordinate n i).atMap (fun p => omega (active s W p))
  have h := w.pull _ (w.op (u.disp n i) (n+1))
  have a := (w.coordinate n i).add h.scale
  have q := e.trans a
  have eq (p : P) (x : Space ι) :
      x i + s.t p * read s (delta n W i) p x +
        s.t p * read s (Evaluation.taylor (formal P ι) X (n+1) W (delta n U i)) p x =
      x i + s.t p * read s (combinedMove n U W i) p x -
        s.t p ^ (n+2) * value x ((evaluate s p).hom
          (Evaluation.coef (n+1) • Evaluation.op (formal P ι) W (n+1) (delta n U i))) := by
    simp only [combinedMove,Evaluation.taylor,Finset.sum_range_succ,read,map_add,map_mul,
      map_pow,eval_X,Evaluation.value_K]
    ring
  obtain ⟨B,hB,hb⟩ := ((w.op (u.disp n i) (n+1)).rat (Evaluation.coef (n+1))).bound
  apply q.trans
  refine ⟨B,hB,fun p x => ?_⟩
  dsimp only;rw [eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (pow_pos (s.pos p) _)]
  exact mul_le_mul_of_nonneg_left (hb p x) (pow_nonneg (s.pos p).le _)

end Vector
end HaefligerThurston.Prefix.Graded
