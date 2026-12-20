import EvaluationUnary
/-!
# Compatibility on arbitrary words, including inverses

The free reduction in the integral identity compares individual letters.
The same estimate also applies to the entire image of any fixed word.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf
variable {ι J L M : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {ts : Terms} {s t : ℝ} {m n : ℕ}

lemma map_eval (ha : AssociativeOn ts L) (hb : AssociativeOn ts M) (f : L →ₗ⁅ℚ⁆ M)
    (w : FreeGroup L) : Exp.eval hb (FreeGroup.map f w) = f (Exp.eval ha w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one,Exp.eval_one,Exp.eval_one,map_zero]
  | of x => rw [FreeGroup.map.of,Exp.eval_of,Exp.eval_of]
  | inv_of x hx => rw [map_inv,Exp.eval_inv,Exp.eval_inv,hx,map_neg]
  | mul u v hu hv => rw [map_mul,Exp.eval_mul,Exp.eval_mul,hu,hv,law_hom]

theorem Alphabet.match_word (P : Alphabet ι J M t n) (Q : Alphabet ι J L s m)
    (E : Existence ι) (hle : n ≤ m) (hb : BCH n ts)
    (hP : AssociativeOn ts M) (hQ : AssociativeOn ts L) (f : L →ₗ⁅ℚ⁆ M)
    (h : ∀ x, Close (time ι J) n (P.gen (f x)) (Q.gen x)) (w : FreeGroup L) :
    Error n (actual (P.word E (FreeGroup.map f w))) (actual (Q.word E w)) := by
  have hp := P.word_carries E hb hP (FreeGroup.map f w)
  have hq := (Q.lower hle).word_carries E hb hQ w
  rw [map_eval hQ hP] at hp
  exact ⟨hp.agree hq (operator_close (h _)),(P.word_regular E _).support P.upper,
    (Q.word_regular E _).support Q.upper⟩

namespace Slots
attribute [local instance] coeffRing
variable {s₀ : ℝ} {N : ℕ}

def Along (k : s < t) (he : t ≤ 1) (U V W : Vec ι J)
    (f : Single ι s N →ₗ⁅ℚ⁆ Pair ι t N) :=
  ∀ w : FreeGroup (Single ι s N), Error N
    (actual ((pair he N U V).word (existence ι) (FreeGroup.map f w)))
    (actual ((letter (k.le.trans he) N W).word (existence ι) w))

theorem all_matches (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (he : t ≤ 1)
    (N : ℕ) (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) (hv : ∀ i, V i ∈ region ι J 0) :
    Along k he U V U (left ι (hs.le.trans h.le) k N) ∧
    Along k he U V V (right ι (hs.le.trans h.le) k N) ∧
    Along k he U V (product U V hu) (merged ι hs h k N) := by
  have common (W : Vec ι J) (Z : ι → Polynomial (A ι 2))
      (hZ : Close (time ι J) N
        ((evalP (both (normalize 4 N U) (normalize 4 N V))).hom ∘ Z) (normalize 4 N W)) :
      Along k he U V W (name ι (hs.le.trans h.le) k N Z) :=
    (pair he N U V).match_word (letter (k.le.trans he) N W) (existence ι)
      (Nat.le_succ N) (bch N) (binaryLaw ι t N) (unaryLaw ι s N) _
      (gen_sub _ k _ _ _ hZ)
  refine ⟨common U (raw ι (0:Fin 2)) ?_,common V (raw ι (1:Fin 2)) ?_,
    common _ (inner ι hs (terms N)) ?_⟩
  · rw [eval_left]; exact fun _ => Cong.refl _ _ _
  · rw [eval_right];exact fun _ => Cong.refl _ _ _
  · rw [eval_inner hs (normalize_support 4 N hu) (normalize_support 4 N hv)]
    have q := normalized_face (bch2 N) (target (existence ι) N U hu)
      (target (existence ι) N V hv) (U:=U) (V:=V)
      (fun i => region_le zero_le_one (hu i)) rfl rfl
    exact fun i => ((q i).symm.power).weaken (by omega)

end Slots
end HaefligerThurston.Evaluation
