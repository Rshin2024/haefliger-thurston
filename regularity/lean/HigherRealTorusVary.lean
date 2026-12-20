import HigherRealTorusPointwise

/-! Two nearby tuples are handled together using an auxiliary field
for their normalized difference. The price is a finite derivative loss. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase AffinePlot.Sheets
open Prefix.Torus (Near)
open TorusJets (Labels)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j n : ℕ}
  {P : TorusJets.Precision} {B : P.Level}

abbrev Duo (ι : Type) (j : ℕ) := Bool × Labels ι j

def twin (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) : Tuple ι (Duo ι j) j where
  slot i a := input ι (false,i,a)
  per _ _ := IsPer.var _ _

def plus (ι : Type) [Fintype ι] [DecidableEq ι] (j n : ℕ) : Tuple ι (Duo ι j) j where
  slot i a := input ι (false,i,a) + time ι (Duo ι j)^n * input ι (true,i,a)
  per _ _ := (IsPer.var _ _).add (((IsPer.time _ _).pow _).mul (IsPer.var _ _))

lemma minus_add_mul {A : Type} [CommRing A] (x y z : A) : x-(x+y*z)=y*(-z) := by ring

lemma twin_plus (ι : Type) [Fintype ι] [DecidableEq ι] (j n : ℕ) (i : Fin j) :
    Close (time ι (Duo ι j)) n ((twin ι j).slot i) ((plus ι j n).slot i) := by
  intro a
  refine ⟨-input ι (true,i,a),?_⟩
  exact minus_add_mul (input ι (false,i,a)) (time ι (Duo ι j)^n) (input ι (true,i,a))

namespace Batch
variable (U V : Batch ι j) (t : Width.Param) (n : ℕ)

def delta : Batch ι j where
  v i := (t.val^n)⁻¹ • (V.v i-U.v i)
  ok i := by
    refine ⟨((V.ok i).smooth.sub (U.ok i).smooth).const_smul ((t.val^n)⁻¹),?_⟩
    intro w x
    simp only [Pi.smul_apply,Pi.sub_apply,(V.ok i).per w,(U.ok i).per w]

def joint : Data ι (Duo ι j) where
  t := t
  v a := if a.1 then ((U.delta V t n).sample t).v a.2 else (U.sample t).v a.2
  per a := by split <;> exact Data.per _ _

lemma joint_base (d : ℕ) :
    (twin ι j).actual d (U.joint V t n) = U.actual t d := U.actual_eq t d

lemma joint_plus (d : ℕ) :
    (plus ι j n).actual d (U.joint V t n) = V.actual t d := by
  let p := U.joint V t n
  have he (i : Fin j) : (atData p).hom ∘ (plus ι j n).slot i = (V.ok i).coords := by
    funext a;apply Subtype.ext;funext x
    change U.v i x a + value x ((time ι (Duo ι j)^n * input ι (true,i,a)).val p) = V.v i x a
    rw [at_time_mul,map_mul,value_K]
    change U.v i x a + t.val^n * (((t.val^n)⁻¹ • (V.v i x - U.v i x)) a) = V.v i x a
    rw [PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (pow_pos t.property.1 _).ne',
      PiLp.sub_apply,add_sub_cancel]
  funext i x
  rw [Tuple.actual,points,translate_value,he,(V.ok i).coords_vector]
  rfl

omit [DecidableEq ι] in
lemma delta_size {L : ℕ} (h : ∀ i, Rapid.Size (V.v i - U.v i) L (t.val^n)) :
    (U.delta V t n).Size L 1 := by
  intro i
  have ht := pow_pos t.property.1 n
  have he := size_smul ((V.ok i).smooth.sub (U.ok i).smooth) (h i) (t.val^n)⁻¹
  rw [abs_of_pos (inv_pos.mpr ht),inv_mul_cancel₀ ht.ne'] at he
  exact he

lemma joint_low {L : ℕ} (hu : U.Size L 1) (h : ∀ i, Rapid.Size (V.v i - U.v i) L (t.val^n)) :
    Low (U.joint V t n) L := by
  rintro ⟨d,a⟩
  cases d with
  | false => exact hu.low t a
  | true => exact (U.delta_size V t n h).low t a

variable {n}

theorem variation (n : ℕ) (x : B.G (standard ι) j) :
    ∃ L : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (t : Width.Param), t.val ≤ δ → ∀ U V : Batch ι j, U.Size L 1 →
        (∀ i, Rapid.Size (V.v i - U.v i) L (t.val^n)) →
        Near (t.val^n*C) (action (U.run t x)) (action (V.run t x)) := by
  let Y := twin ι j
  let Z := plus ι j n
  have he := output_close (F:=fun p => (Y.move x).out p) (G:=fun p => (Z.move x).out p)
    (Y.vary Z x (twin_plus _ _ _)) (Y.move x).actual (Z.move x).actual
  obtain ⟨L,δ,c,hd,hc,h⟩ := he.near
  refine ⟨L,δ,c,hd,hc,fun t ht U V hu hs => ?_⟩
  have q := h (U.joint V t n) ht (U.joint_low V t n hu hs)
  rw [specialize (U:=U) t Y (p:=U.joint V t n) rfl (U.joint_base V t n P.d) x,
    specialize (U:=V) t Z (p:=U.joint V t n) rfl (U.joint_plus V t n P.d) x] at q
  exact q

end Batch
end HaefligerThurston.TorusCalc
