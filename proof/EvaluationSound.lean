import EvaluationUniversal
/-!
# Applying the universal template to the actual tuple and product

The two unary substitutions and the product use the same evaluation
rule. All free words on either alphabet give smooth compactly supported
diffeomorphisms. The three matching statements apply to every letter,
hence to every occurrence in the given finite identity.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Summation
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ}
  {hs : 0 < s₀} {h : s₀ < s} {k : s < t} {hN : 4 < N}

def UnaryGood (E : Existence ι) (he : s ≤ 1) (U : Vec ι J)
    (u : Word (Single ι s N)) :=
  (∀ w : FreeGroup (Single ι s N), Regular s ((letter he N U).word E w) ∧
    Error 1 (actual ((letter he N U).word E w)) (fixed ι J)) ∧
  Error (N+1) (actual ((letter he N U).word E (freeVal u))) (points (translate 4 U))

def PairGood (E : Existence ι) (he : t ≤ 1) (U V : Vec ι J)
    (v : Word (FreeGroup (Pair ι t N))) :=
  (∀ w : FreeGroup (Pair ι t N), Regular t ((pair he N U V).word E w) ∧
    Error 1 (actual ((pair he N U V).word E w)) (fixed ι J)) ∧
  (∀ e ∈ v, Error N (actual ((pair he N U V).word E e.2)) (fixed ι J))

def Match (E : Existence ι) (k : s < t) (he : t ≤ 1) (U V W : Vec ι J)
    (f : Single ι s N → Pair ι t N) :=
  ∀ x, Error N (actual ((pair he N U V).render E (f x)))
    (actual ((letter (k.le.trans he) N W).render E x))

def Sound (T : Template ι hs h k hN) (E : Existence ι) (he : t ≤ 1)
    (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) :=
  let W := product U V hu
  UnaryGood E (k.le.trans he) U T.u ∧
  UnaryGood E (k.le.trans he) V T.u ∧
  UnaryGood E (k.le.trans he) W T.u ∧
  PairGood E he U V T.v ∧
  (∀ p x, points (translate 4 W) p x =
    points (translate 4 U) p (points (translate 4 V) p x)) ∧
  Match E k he U V U (left ι (hs.le.trans h.le) k N) ∧
  Match E k he U V V (right ι (hs.le.trans h.le) k N) ∧
  Match E k he U V W (merged ι hs h k N)

namespace Template
variable (T : Template ι hs h k hN) (E : Existence ι)

theorem unary (he : s ≤ 1) (U : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) :
    UnaryGood E he U T.u := by
  let P := letter he N U
  constructor
  · intro w
    have hr := P.word_regular E w
    exact ⟨hr, P.high E (by omega) (bch1 N) (unaryLaw ι s N) w,
      hr.support he, fixed_support _ _⟩
  · exact ⟨recover E hs h he hN (bch1 N) T.target U hu,
      (P.word_regular E _).support he, input_support hu 4⟩

theorem binary (he : t ≤ 1) (U V : Vec ι J) : PairGood E he U V T.v := by
  let P := pair he N U V
  constructor
  · intro w
    have hr := P.word_regular E w
    exact ⟨hr, P.high E (by omega) (bch N) (binaryLaw ι t N) w, hr.support he, fixed_support _ _⟩
  · intro e he'
    exact ⟨P.relator E (bch N) (binaryLaw ι t N) (T.relators e he'),
      (P.word_regular E _).support he, fixed_support _ _⟩

theorem sound (he : t ≤ 1) (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0)
    (hv : ∀ i, V i ∈ region ι J 0) : Sound T E he U V hu := by
  have he' := k.le.trans he
  refine ⟨T.unary E he' U hu,T.unary E he' V hv,
    T.unary E he' _ (product_inside U V hu hv),T.binary E he U V,product_value U V hu,
    fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact ⟨match_left E hs h k he U V x,
      ((pair he N U V).regular E _).support he, ((letter he' N U).regular E _).support he'⟩
  · exact ⟨match_right E hs h k he U V x,
      ((pair he N U V).regular E _).support he, ((letter he' N V).regular E _).support he'⟩
  · exact ⟨match_inner E hs h k he U V hu hv (bch2 N) x,
      ((pair he N U V).regular E _).support he,
      ((letter he' N (product U V hu)).regular E _).support he'⟩

end Template

/-- A single finite word template at the prescribed precision works for
all specializations. Its existence is independent of the ODE theorem. -/
theorem uniform_words (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (he : t ≤ 1) (hN : 4 < N) :
    ∃ T : Template ι hs h k hN, ∀ (E : Existence ι) (J : Type) (U V : Vec ι J)
      (hu : ∀ i, U i ∈ region ι J 0), (∀ i, V i ∈ region ι J 0) → Sound T E he U V hu := by
  obtain ⟨T⟩ := exists_template ι hs h k hN
  exact ⟨T,fun E _ => T.sound E he⟩

end HaefligerThurston.Evaluation.Slots
