import HigherRealTorusLetters
import HigherRealTorusRun

/-! Matching an actual face against an earlier torus template.
All logarithms use the same normalization at the given pass. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase Polynomial
open TorusJets (Labels Coeff CoeffAt)
open TorusJets.Precision (vars vars_per)
open Evaluation.Slots.Arity (Selection)
attribute [local instance] TorusJets.coeffRing

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {j r n : ℕ}
  {P : TorusJets.Precision} {B C' : P.Level}

def pickSlot (s : Option (Fin (n+1))) (i : Fin n) : Selection (n+1) :=
  match s with
  | none => .one i.succ
  | some a => if i.val < a.val then .one i.castSucc else
      if i.val = a.val then .merge i.castSucc i.succ else .one i.succ

def actSlot {G : Type} [Group G] (x : Fin r → G) : Selection r → G
  | .one i => x i
  | .merge i j => x i * x j

lemma slot_is_face {G : Type} [Group G] (x : Fin (n+1) → G) (s : Option (Fin (n+1))) :
    actSlot x ∘ pickSlot s = Prelim.face s x := by
  funext i
  cases s with
  | none => rfl
  | some a =>
    simp only [Function.comp_apply,pickSlot,Prelim.face,Prelim.mergeAt,Fin.contractNth]
    split_ifs <;> rfl

namespace Tuple
variable (U : Tuple ι J r)

def operand (d : ℕ) : Selection r → Vec ι J
  | .one i => U.slot i
  | .merge i j => face d (U.slot i) (U.slot j) (U.per i)

lemma operand_per (d : ℕ) (a : Selection r) : Field (U.operand d a) := by
  cases a with
  | one i => exact U.per _
  | merge i j => exact (U.per i).face (U.per j) d

def faceTuple (d : ℕ) (v : Fin j → Selection r) : Tuple ι J j :=
  ⟨U.operand d ∘ v, fun i => U.operand_per d (v i)⟩

def normalMotion (P : TorusJets.Precision) (i : Fin r) : Motion ι J P.d :=
  ⟨P.positive,normalize P.d P.T (U.slot i),(U.per i).normal _ _⟩

set_option maxHeartbeats 650000 in
lemma compatibility (P : TorusJets.Precision) (a : Selection r) :
    Close (time ι J) P.T
      ((evalP (U.args P)).hom ∘ P.pick (actSlot (P.tuple (standard ι) r) a))
      (normalize P.d P.T (U.operand P.d a)) := by
  cases a with
  | one i =>
    rw [actSlot,P.pick_tuple,U.raw,operand]
    exact fun _ => Cong.refl _ _ _
  | merge i j =>
    rw [actSlot,operand]
    let X := P.tuple (standard ι) r
    have he := P.picked_product (X i) (X j)
    have hm := merge_map (ι:=ι) (A:=CoeffAt ι r) (B:=R ι J)
      (C:=TorusJets.PD ι (Labels ι r)) (D:=chart ι J) (evalP (U.args P)) (Polynomial.X^P.d) (Slots.terms P.H)
      (P.pick (X i)) (P.pick (X j))
    unfold X at hm
    rw [P.pick_tuple,P.pick_tuple,map_pow,evalP_X,U.raw,U.raw] at hm
    have hn := normalized_face ((Slots.bch2 P.H).down (by unfold TorusJets.Precision.H;omega :
      P.T+2 ≤ P.H+2)) (U.normalMotion P i) (U.normalMotion P j) (U:=U.slot i) (V:=U.slot j)
      (U.per i) rfl rfl
    intro l
    apply (eval_cong (U.args P) (he l)).trans
    change Cong _ _ (((evalP (U.args P)).hom ∘ P.combine (P.pick (X i)) (P.pick (X j))) l) _
    unfold X TorusJets.Precision.combine
    rw [P.pick_tuple,P.pick_tuple,hm]
    exact (hn l).symm.power.weaken (Nat.le_mul_of_pos_left _ P.positive)

lemma earlier (h : B.Later C') (hle : C'.N ≤ P.T) (s : Fin j → Selection r)
    (x : B.G (standard ι) j) :
    let v := actSlot (P.tuple (standard ι) r) ∘ s
    Close (time ι J) C'.N
      (U.move (h.step (standard ι) r (B.send (vars_per v) x))).coords
      ((U.faceTuple P.d s).move x).coords := by
  intro v
  apply Motion.match_coord
  rw [move_generator,move_generator]
  have he : Close (time ι J) C'.N
      ((evalP (U.args P)).hom ∘ vars v) ((U.faceTuple P.d s).args P) := by
    rintro ⟨a,i⟩
    exact (U.compatibility P (s a) i).weaken hle
  intro i
  have e := (h.spec (B.send (vars_per v) x) i).trans
    ((B.send_spec (vars_per v) x i).weaken h.high)
  apply (eval_cong (U.args P) e).trans
  rw [Function.comp_apply,← RingHom.comp_apply,eval_comp]
  exact eval_close he _

lemma log_at {A : Type} [CommRing A] [Algebra ℚ A] {D : Chart ι A}
    {X Y : ι → A} {z : A} (hz : Flat D z) (h : Close z n X Y) (u : A) (a l : ℕ) :
    Close z n (log D u a X l) (log D u a Y l) := by
  induction l with
  | zero => exact fun _ => Cong.refl _ _ _
  | succ l ih =>
    intro i
    apply Cong.sub _ (h i)
    apply (Cong.refl z n u).mul
    exact Cong.sum fun k _ => (Cong.refl _ _ _).mul
      ((op_close hz ih (k+2) (Cong.refl _ _ _)).smul _)

lemma vary (V : Tuple ι J r) (x : B.G (standard ι) r)
    (h : ∀ i, Close (time ι J) n (U.slot i) (V.slot i)) :
    Close (time ι J) n (U.move x).coords (V.move x).coords := by
  apply Motion.match_coord
  rw [move_generator,move_generator]
  have he : Close (time ι J) n (U.args P) (V.args P) := by
    rintro ⟨a,i⟩
    exact log_at (time_flat ι J) (h a) (time ι J^P.d) P.T P.T i
  exact fun i => eval_close he _

end Tuple
end HaefligerThurston.TorusCalc
