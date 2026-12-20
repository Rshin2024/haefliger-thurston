import EvaluationRecover
/-!
# Matching all three families of letters in the word identity
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf
attribute [local instance] coeffRing
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ} {ts : Terms}

def product (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) :=
  face 4 U V (fun i => region_le zero_le_one (hu i))

lemma product_inside (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0)
    (hv : ∀ i, V i ∈ region ι J 0) :
    ∀ i, product U V hu i ∈ region ι J 0 := face_support _ _ _ _ hu hv

lemma product_value (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0)
    (p : Data ι J) (x : Smooth.Space ι) :
    points (translate 4 (product U V hu)) p x =
      points (translate 4 U) p (points (translate 4 V) p x) := face_value _ _ _ _ p x

variable (E : Existence ι) (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (he : t ≤ 1)
  (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) (hv : ∀ i, V i ∈ region ι J 0)

theorem match_left (x : Single ι s N) :
    Agree N
      (actual ((pair he N U V).render E (name ι (hs.le.trans h.le) k N (raw ι (0:Fin 2)) x)))
      (actual ((letter (k.le.trans he) N U).render E x)) := by
  apply Alphabet.matched _ _ _ (Nat.le_succ N)
  apply gen_sub
  rw [eval_left]
  exact fun _ => Cong.refl _ _ _

theorem match_right (x : Single ι s N) :
    Agree N
      (actual ((pair he N U V).render E (name ι (hs.le.trans h.le) k N (raw ι (1:Fin 2)) x)))
      (actual ((letter (k.le.trans he) N V).render E x)) := by
  apply Alphabet.matched _ _ _ (Nat.le_succ N)
  apply gen_sub
  rw [eval_right]
  exact fun _ => Cong.refl _ _ _

include hv in
theorem match_inner (hb : BCH (N+2) ts) (x : Single ι s N) :
    Agree N
      (actual ((pair he N U V).render E (name ι (hs.le.trans h.le) k N (inner ι hs ts) x)))
      (actual ((letter (k.le.trans he) N (product U V hu)).render E x)) := by
  apply Alphabet.matched _ _ _ (Nat.le_succ N)
  apply gen_sub
  rw [eval_inner hs (normalize_support 4 N hu) (normalize_support 4 N hv)]
  have q := normalized_face hb (target E N U hu) (target E N V hv) (U:=U) (V:=V)
    (fun i => region_le zero_le_one (hu i)) rfl rfl
  exact fun i => ((q i).symm.power).weaken (by omega)

end HaefligerThurston.Evaluation.Slots
