import HigherRealTorusEuler

/-! The letter of a torus template, evaluated by its actual negative
flow after substituting the normalized input logarithms. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase Polynomial
open TorusJets (Labels Coeff CoeffAt)
attribute [local instance] TorusJets.coeffRing

variable {ι J I K' : Type} [Fintype ι] [DecidableEq ι] {j r n : ℕ}
  {P : TorusJets.Precision} {B : P.Level}

set_option maxHeartbeats 550000 in
lemma eval_comp (v : K' → R ι J) (s : I → Coeff ι K') :
    (evalP v).hom.comp (TorusJets.subst s).hom =
      (evalP ((evalP v).hom ∘ s)).hom := by
  have e : (evalP v).comp (TorusJets.base ι K') = fixed ι J := by
    have h : ((evalP v).comp (TorusJets.base ι K')).hom = (fixed ι J).hom := by
      apply RingHom.ext
      intro a
      change (evalP v).hom (C (MvPolynomial.C a)) = _
      rw [evalP_C,substitute_C]
    exact DiffMap.mk.injEq _ _ _ _ _ _ |>.mpr h
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,TorusJets.subst_C,evalP_C]
    have h := Evaluation.chain (ι:=ι) (J:=I) (A:=Fun ι) (B:=Coeff ι K') (H:=R ι J)
      (C₀:=Smooth.chart ι) (D:=TorusJets.PD ι K') (E:=chart ι J)
      (TorusJets.base ι K') (evalP v) s
    rw [e] at h
    exact DFunLike.congr_fun h a
  · rw [RingHom.comp_apply,TorusJets.subst_X,evalP_X,evalP_X]

lemma eval_close {v w : I → R ι J} (h : Close (time ι J) n v w)
    (p : Coeff ι I) : Cong (time ι J) n ((evalP v).hom p) ((evalP w).hom p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [RingHom.map_add,RingHom.map_add];exact i.add j
  | monomial k x =>
    rw [← C_mul_X_pow_eq_monomial,RingHom.map_mul,RingHom.map_mul,
      RingHom.map_pow,RingHom.map_pow,evalP_X,evalP_X,evalP_C,evalP_C]
    exact (Evaluation.eval_close (fixed ι J) (time_flat ι J) h x).mul (Cong.refl _ _ _)

lemma eval_cong (v : I → R ι J) {f g : Coeff ι I} (h : Cong X n f g) :
    Cong (time ι J) n ((evalP v).hom f) ((evalP v).hom g) := by
  have he := h.map (evalP v).hom
  rwa [evalP_X] at he

structure Tuple (ι J : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) where
  slot : Fin j → Vec ι J
  per : ∀ i, Field (slot i)

namespace Tuple
variable (U : Tuple ι J j)

def args (P : TorusJets.Precision) : Labels ι j → R ι J :=
  fun a => normalize P.d P.T (U.slot a.1) a.2

lemma args_per (P : TorusJets.Precision) (a : Labels ι j) : IsPer (U.args P a) :=
  (U.per a.1).normal P.d P.T a.2

def field (x : B.G (standard ι) j) : Vec ι J := (evalP (U.args P)).hom ∘ B.packed x

lemma field_per (x : B.G (standard ι) j) : Field (U.field x) :=
  fun i => evalP_per (U.args_per P) (TorusJets.pack_per x.log i)

lemma field_pos (x : B.G (standard ι) j) (i : ι) : time ι J ∣ U.field x i := by
  have he := map_dvd (evalP (U.args P)).hom
    (TorusJets.Encode.positive (TorusJets.closed (standard ι) _) B.pos x.log i)
  rw [evalP_X] at he;exact he

def move (x : B.G (standard ι) j) : Motion ι J 1 where
  pos := Nat.zero_lt_one
  X i := (U.field_pos x i).choose
  per i := by
    apply IsPer.divide (n:=1)
    rw [pow_one,← (U.field_pos x i).choose_spec]
    exact U.field_per x i

lemma move_generator (x : B.G (standard ι) j) : (U.move x).generator = U.field x := by
  funext i;rw [Motion.generator,pow_one]
  exact (U.field_pos x i).choose_spec.symm

lemma raw (P : TorusJets.Precision) (a : Fin j) :
    (evalP (U.args P)).hom ∘ TorusJets.raw ι a = normalize P.d P.T (U.slot a) := by
  funext i;rw [Function.comp_apply,TorusJets.raw,evalP_C,substitute_X,multi_zero];rfl

lemma product (x y : B.G (standard ι) j) :
    Close (time ι J) B.N (U.move (x*y)).coords ((U.move y).hom ∘ (U.move x).coords) := by
  apply Motion.product ((Slots.bch P.H).down B.high)
  rw [U.move_generator,U.move_generator,U.move_generator,field,field,field,← map_one (evalP (U.args P)).hom,
    ← merge_map]
  exact fun i => eval_cong _ (B.product x y i)

lemma original (B : P.Level) (h : B.N ≤ P.T) (i : Fin j) :
    Close (time ι J) B.N (U.move (B.input (standard ι) j (P.tuple (standard ι) j i))).coords
      (translate P.d (U.slot i)) := by
  let F : Motion ι J P.d := ⟨P.positive,normalize P.d P.T (U.slot i),(U.per i).normal _ _⟩
  have he : Close (time ι J) B.N
      (U.move (B.input (standard ι) j (P.tuple (standard ι) j i))).generator F.generator := by
    rw [U.move_generator]
    intro a
    apply (eval_cong (U.args P) (B.input_spec (P.tuple (standard ι) j i) a)).trans
    rw [P.tuple_spec,map_mul,map_pow,evalP_X]
    have t := congrFun (U.raw P i) a
    rw [Function.comp_apply] at t
    rw [t]
    exact Cong.refl _ _ _
  intro a
  exact (Motion.match_coord _ _ he a).trans
    (((F.inverse_input (n:=P.T) (U.slot i) rfl a).power).weaken
      (h.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ P.positive))))

end Tuple
end HaefligerThurston.TorusCalc
