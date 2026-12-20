import HigherRealTorusPer

/-! Comparison of generator labels, normalized logarithms and actual
products in the periodic tame ring. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase AffinePlot.Sheets

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {d e n : ℕ}

lemma taylor_close {X Y : Vec ι J} (h : Close (time ι J) n X Y) (f : R ι J) :
    Cong (time ι J) n (taylor (chart ι J) 1 n X f) (taylor (chart ι J) 1 n Y f) :=
  Cong.sum fun k _ => (Cong.refl _ _ _).mul ((op_close (time_flat ι J) h k (Cong.refl _ _ _)).smul _)

lemma scaled_merge {A : Type} [CommRing A] [Algebra ℚ A] {C : Chart ι A} {z : A}
    (hz : Flat C z) (ts : Hopf.Terms) (U V : ι → A) :
    (fun i => z * merge C z ts U V i) =
      merge C 1 ts (fun i => z*U i) (fun i => z*V i) := by
  have he := insert_scale hz 1 ts U V
  rw [insert_twist,one_smul,one_smul] at he
  exact he

namespace Motion

variable (F : TorusCalc.Motion ι J d) (G : TorusCalc.Motion ι J e)

def generator : Vec ι J := fun i => (time ι J)^d * F.X i

lemma expanded (n : ℕ) (f : R ι J) :
    Cong (time ι J) n (F.hom f) (taylor (chart ι J) 1 n F.generator f) := by
  have he := taylor_scale ((time_flat ι J).pow d) F.X n f 1
  rw [one_mul] at he
  rw [show taylor (chart ι J) 1 n F.generator f = _ from he]
  exact (F.expansion n f).power.weaken (Nat.le_mul_of_pos_left _ F.pos)

lemma match_coord (h : Close (time ι J) n F.generator G.generator) :
    Close (time ι J) n F.coords G.coords := by
  intro i
  exact (F.expanded _ _).trans ((taylor_close h _).trans (G.expanded _ _).symm)

lemma actual (p : Data ι J) : (change F.coords p).fn = action (F.out p) := by
  rw [F.action_out];exact funext (F.coordinate_value p)

lemma first_order :
    Close (time ι J) 1 F.coords (chart ι J).coord := by
  intro i
  have h := F.expanded 1 ((chart ι J).coord i)
  simp only [taylor,Finset.sum_range_one,pow_zero,coef_zero,op_zero,one_smul,one_mul] at h
  exact h

lemma product {ts : Hopf.Terms} (hb : BCH n ts)
    (A B : TorusCalc.Motion ι J 1) (H : TorusCalc.Motion ι J e)
    (h : Close (time ι J) n H.generator
      (merge (chart ι J) 1 ts A.generator B.generator)) :
    Close (time ι J) n H.coords (B.hom ∘ A.coords) := by
  have he := scaled_merge (time_flat ι J) ts A.X B.X
  have h' : Close (time ι J) n H.generator
      (merge (chart ι J) 1 ts (fun i => time ι J * A.X i) (fun i => time ι J * B.X i)) := by
    have eu (Q : TorusCalc.Motion ι J 1) : Q.generator = (fun i => time ι J * Q.X i) := by
      unfold generator; rw [pow_one]
    rwa [eu A,eu B] at h
  have h'' : Close (time ι J) n H.generator
      (fun i => time ι J * merge (chart ι J) (time ι J) ts A.X B.X i) :=
    Eq.mpr (congrArg (Close (time ι J) n H.generator) he) h'
  intro i
  have e := actual_bch hb A B ((chart ι J).coord i)
  rw [pow_one] at e
  have hw := taylor_close h'' ((chart ι J).coord i)
  have hk := taylor_scale (time_flat ι J) (merge (chart ι J) (time ι J) ts A.X B.X)
    n ((chart ι J).coord i) 1
  rw [one_mul] at hk
  erw [hk] at hw
  exact (H.expanded _ _).trans (hw.trans e.symm)

lemma product_actual (A B : TorusCalc.Motion ι J 1) (p : Data ι J) :
    (change (B.hom ∘ A.coords) p).fn = action (A.out p * B.out p) := by
  rw [action_mul,← A.actual,B.action_out]
  funext x
  ext i
  rw [← Map.value_coord,change_coord,Function.comp_apply,Function.comp_apply,← Map.value_coord,change_coord]
  rfl

end Motion

lemma merge_map {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] {C : Chart ι A} {D : Chart ι B} (f : DiffMap C D)
    (z : A) (ts : Hopf.Terms) (X Y : ι → A) :
    f.hom ∘ merge C z ts X Y = merge D (f.hom z) ts (f.hom ∘ X) (f.hom ∘ Y) := by
  have he (R : Type) [CommRing R] [Algebra ℚ R] (B : Chart ι R) (z : R) (x y : ι → R) :
      Evaluation.insert B z 1 ts x y = merge B z ts x y := by
    simpa only [one_smul] using insert_twist B z 1 ts x y
  rw [← he, f.insert_map,map_one,he]

end HaefligerThurston.TorusCalc
