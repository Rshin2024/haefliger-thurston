import HigherRealTorusBatch

/-! Pointwise estimates for the original letters, products and actual
faces after reading the unsmoothed expressions. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase AffinePlot.Sheets
open Prefix.Torus (Near)
open TorusJets (Labels)
open TorusJets.Precision (vars_per)
open Evaluation.Slots.Arity (Selection)
attribute [local instance] TorusJets.coeffRing

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {j r n : ℕ}
  {P : TorusJets.Precision} {B C : P.Level}

lemma Bound.near {F G : Maps ι J} (h : Bound n (fun p => F p - G p)) :
    ∃ L : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ p : Data ι J, p.t.val ≤ δ → Low p L → Near (p.t.val^n*C) (F p) (G p) := by
  obtain ⟨L,δ,hd,e⟩ := h
  obtain ⟨C,hC,b⟩ := e 0
  refine ⟨L,δ,C,hd,hC,fun p ht hl x => ?_⟩
  have he := (b p 1 le_rfl ht hl (by rw [zero_add];exact hl) x).value
  rw [mul_one] at he
  exact he

lemma point_bound {F G : Maps ι (Labels ι j)} (h : Bound n (fun p => F p - G p)) :
    ∃ L : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (t : Width.Param), t.val ≤ δ → ∀ U : Batch ι j, U.Size L 1 →
        Near (t.val^n*C) (F (U.sample t)) (G (U.sample t)) := by
  obtain ⟨L,δ,C,a,c,e⟩ := h.near
  exact ⟨_,_,_,a,c,fun t ht U hl => e _ ht (hl.low _)⟩

namespace Batch

lemma original (B : P.Level) (h : B.N ≤ P.T) (i : Fin j) :
    ∃ L : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (t : Width.Param), t.val ≤ δ → ∀ U : Batch ι j, U.Size L 1 →
        Near (t.val^B.N*C)
          (action (U.run t (B.input (standard ι) j (P.tuple (standard ι) j i)))) (U.actual t P.d i) := by
  let V := standardTuple ι j
  let x := B.input (standard ι) j (P.tuple (standard ι) j i)
  have hx := bound_of_close (V.original B h i)
    (F:=fun p => action ((V.move x).out p)) (G:=fun p => V.actual P.d p i)
    (funext (V.move x).actual) rfl
    (fun p => per_sub (action_deck _) (V.actual_equiv P.d p i))
  obtain ⟨L,δ,c,a,b,e⟩ := point_bound hx
  refine ⟨L,δ,c,a,b,fun t ht U hl => ?_⟩
  have he := e t ht U hl
  rw [← U.actual_eq]
  exact he

set_option maxHeartbeats 540000 in
lemma product (x y : B.G (standard ι) j) :
    ∃ L : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (t : Width.Param), t.val ≤ δ → ∀ U : Batch ι j, U.Size L 1 →
        Near (t.val^B.N*C) (action (U.run t (x*y))) (action (U.run t x * U.run t y)) := by
  let V := standardTuple ι j
  have he := output_close
    (F:=fun p => (V.move (x*y)).out p) (G:=fun p => (V.move x).out p * (V.move y).out p)
    (V.product x y) (V.move (x*y)).actual (Motion.product_actual (V.move x) (V.move y))
  obtain ⟨L,δ,c,a,b,e⟩ := point_bound he
  exact ⟨L,δ,c,a,b,e⟩

def Faces (U : Batch ι r) (V : Batch ι j) (t : Width.Param) (d : ℕ)
    (s : Fin j → Selection r) :=
  ∀ i, V.actual t d i = match s i with
    | .one a => U.actual t d a
    | .merge a b => U.actual t d a ∘ U.actual t d b

lemma face_slot {U : Batch ι r} {V : Batch ι j} {t : Width.Param} {d : ℕ} {s : Fin j → Selection r}
    (h : U.Faces V t d s) :
    ((standardTuple ι r).faceTuple d s).actual d (U.sample t) = V.actual t d := by
  funext i
  rw [h i]
  change points (translate d ((standardTuple ι r).operand d (s i))) _ = _
  rw [← U.actual_eq]
  cases s i with
  | one a => rfl
  | merge a b => exact funext (face_value d _ _ _ _)

lemma earlier (h : B.Later C) (hle : C.N ≤ P.T) (s : Fin j → Selection r)
    (x : B.G (standard ι) j) :
    let v := actSlot (P.tuple (standard ι) r) ∘ s
    ∃ L : ℕ, ∃ δ c : ℝ, 0 < δ ∧ 0 ≤ c ∧ ∀ (t : Width.Param), t.val ≤ δ →
      ∀ U : Batch ι r, U.Size L 1 → ∀ V : Batch ι j, U.Faces V t P.d s →
        Near (t.val^C.N*c)
          (action (U.run t (h.step (standard ι) r (B.send (vars_per v) x))))
          (action (V.run t x)) := by
  intro v
  let W := standardTuple ι r
  let y := h.step (standard ι) r (B.send (vars_per v) x)
  let Z := W.faceTuple P.d s
  have he := output_close (F:=fun p => (W.move y).out p) (G:=fun p => (Z.move x).out p)
    (W.earlier h hle s x) (W.move _).actual (Z.move _).actual
  obtain ⟨L,δ,c,a,b,e⟩ := point_bound he
  refine ⟨L,δ,c,a,b,fun t ht U hl V hv => ?_⟩
  have hq := e t ht U hl
  rw [specialize (U:=V) t Z (p:=U.sample t) rfl (face_slot hv) x] at hq
  exact hq

end Batch
end HaefligerThurston.TorusCalc
