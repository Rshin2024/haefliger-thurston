import EvaluationTokens
import HopfDefect
/-!
# Exact multiplicativity defect in controlled smooth maps

The integral template supplies the finite free replacement plan. Its
discrepancies and relators have identity action modulo time^N. The same
is true of their conjugates under all transformations used by the plan.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Summation
attribute [local instance] coeffRing
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ}
  {hs : 0 < s₀} {h : s₀ < s} {k : s < t}

def unaryToken (k : s < t) (he : t ≤ 1) (hN : 4 < N) (U : Vec ι J) :
    Single ι s N → GroupAt ι J t N :=
  (letter (k.le.trans he) N U).token (existence ι) k.le (by omega) (Nat.le_succ N)

def binaryToken (he : t ≤ 1) (hN : 4 < N) (U V : Vec ι J) :
    Pair ι t N → GroupAt ι J t N :=
  (pair he N U V).token (existence ι) le_rfl (by omega) le_rfl

namespace Template
variable {hN : 4 < N} (T : Template ι hs h k hN) (he : t ≤ 1) (U V : Vec ι J)
  (hu : ∀ i, U i ∈ region ι J 0) (hv : ∀ i, V i ∈ region ι J 0)

def plan : Rewrite.Plan (Single ι s N) (Pair ι t N) where
  u := T.u
  v := T.v
  l := left ι (hs.le.trans h.le) k N
  r := right ι (hs.le.trans h.le) k N
  m := merged ι hs h k N
  eqn := T.equality

include hv in
theorem call : T.plan.Call Silent (unaryToken k he hN U) (unaryToken k he hN V)
    (unaryToken k he hN (product U V hu)) (binaryToken he hN U V) := by
  have common (W : Vec ι J) (Z : ι → Polynomial (A ι 2))
      (hZ : Close (time ι J) N
        ((evalP (both (normalize 4 N U) (normalize 4 N V))).hom ∘ Z) (normalize 4 N W))
      (x : Single ι s N) :
      Silent (((binaryToken he hN U V) (name ι (hs.le.trans h.le) k N Z x))⁻¹ *
        unaryToken k he hN W x) :=
    (pair he N U V).token_match (existence ι) (letter (k.le.trans he) N W)
      le_rfl k.le (by omega) le_rfl (Nat.le_succ N) _ _ (gen_sub _ k _ _ _ hZ x)
  constructor
  · apply common U (raw ι (0:Fin 2))
    rw [eval_left]; exact fun _ => Cong.refl _ _ _
  · apply common V (raw ι (1:Fin 2))
    rw [eval_right]; exact fun _ => Cong.refl _ _ _
  · apply common _ (inner ι hs (terms N))
    rw [eval_inner hs (normalize_support 4 N hu) (normalize_support 4 N hv)]
    have q := normalized_face (bch2 N) (Slots.target (existence ι) N U hu)
      (Slots.target (existence ι) N V hv) (U:=U) (V:=V)
      (fun i => region_le zero_le_one (hu i)) rfl rfl
    exact fun i => ((q i).symm.power).weaken (by omega)
  · intro e he'
    exact (pair he N U V).token_relator (existence ι) le_rfl (by omega) (bch N)
      (binaryLaw ι t N) (T.relators e he')

def defect : Word (GroupAt ι J t N) := T.plan.D
  (unaryToken k he hN U) (unaryToken k he hN V)
  (unaryToken k he hN (product U V hu)) (binaryToken he hN U V)

def targetWord : Word (GroupAt ι J t N) := T.plan.S (unaryToken k he hN U)

theorem identity :
    val (T.defect he U V hu) = val (T.targetWord he U) * val (T.targetWord he V) *
      (val (T.targetWord he (product U V hu)))⁻¹ := T.plan.exact_defect _ _ _ _

theorem length : (T.defect he U V hu).length = 6*T.u.length + T.v.length :=
  T.plan.length_D _ _ _ _

include hv in
theorem mixed (e : GroupAt ι J t N × GroupAt ι J t N) (hm : e ∈ T.defect he U V hu) :
    Silent e.1 ∨ Silent e.2 := by
  have clean (g : GroupAt ι J t N) (hg : Rewrite.Tagged Silent g) : Silent g := by
    obtain ⟨a,b,hb,rfl⟩ := hg
    exact hb.conj _
  exact (T.plan.mixed_D (T.call he U V hu hv) e hm).imp (clean _) (clean _)

theorem target_val :
    (val (T.targetWord he U)).val =
      (letter (k.le.trans he) N U).word (existence ι) (freeVal T.u) := by
  rw [targetWord,Rewrite.Plan.S,Rewrite.eval_val]
  exact (letter (k.le.trans he) N U).token_lift (existence ι) k.le (by omega) (Nat.le_succ N) _

end Template
end HaefligerThurston.Evaluation.Slots
