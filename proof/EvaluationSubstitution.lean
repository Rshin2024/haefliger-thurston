import EvaluationSpecialize
/-!
# Composing the universal and actual substitutions
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Polynomial Jets
attribute [local instance] coeffRing
variable {ι J : Type} [Fintype ι] [DecidableEq ι]
  {j N : ℕ} {s₀ s t : ℝ}

lemma evalP_close {v w : Args ι J j} (h : Close (time ι J) N v w)
    (p : (A ι j)[X]) : Cong (time ι J) N ((evalP v).hom p) ((evalP w).hom p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [RingHom.map_add,RingHom.map_add]; exact hp.add hq
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,RingHom.map_mul,RingHom.map_mul,RingHom.map_pow,
      RingHom.map_pow,evalP_X,evalP_X,evalP_C,evalP_C]
    exact (eval_close (fromWidth ι J) (time_flat ι J) h a).mul (Cong.refl _ _ _)

lemma coeff_after_eval (v : Args ι J j) :
    (evalP v).comp (coefficients ι j) = fromWidth ι J := by
  have h : ((evalP v).comp (coefficients ι j)).hom = (fromWidth ι J).hom := by
    apply RingHom.ext
    intro a
    change (evalP v).hom (C (MvPolynomial.C a)) = _
    rw [evalP_C,substitute_C]
  exact DiffMap.mk.injEq _ _ _ _ _ _ |>.mpr h

set_option maxHeartbeats 500000 in
lemma after_slot (s : ℝ) (v : Args ι J 2) (V : ι → (A ι 2)[X]) :
    (evalP v).hom.comp (slot s V).ext.hom =
      (evalP (fun p : Fin 1 × ι => (evalP v).hom (V p.2))).hom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, Poly.Sub.ext_C, evalP_C]
    have e := Evaluation.chain (ι:=ι) (J:=Fin 1 × ι) (A:=Width.Ring ι)
      (B:=Polynomial (A ι 2)) (H:=R ι J) (C₀:=Width.chart ι)
      (D:=Poly.poly (D ι 2)) (E:=chart ι J)
      (coefficients ι 2) (evalP v) (fun p => V p.2)
    rw [coeff_after_eval] at e
    exact DFunLike.congr_fun e a
  · rw [RingHom.comp_apply,Poly.Sub.ext_X,evalP_X,evalP_X]

/-- The first projection is a change from N+1 to N, even on the merged
face. The same holds when the supplied argument has an error of order N. -/
theorem gen_sub (hs : 0 ≤ s) (k : s < t) (v : Args ι J 2)
    (V : ι → (A ι 2)[X]) (U : Vec ι J)
    (hu : Close (time ι J) N ((evalP v).hom ∘ V) U) (x : Single ι s N) :
    Close (time ι J) N
      (gen t 1 N v (name ι hs k N V x))
      (gen s 2 (N+1) (fun p : Fin 1 × ι => U p.2) x) := by
  intro i
  have h1 := second_close hs k (morph s 2 (N+1) V x) i
  have h2 := (spec V x i).weaken (Nat.le_succ N)
  have h3 := (h1.trans h2).map (B:=R ι J) (evalP v).hom
  rw [evalP_X] at h3
  apply h3.trans
  rw [Function.comp_apply, ←RingHom.comp_apply, after_slot]
  exact evalP_close (v:=fun p : Fin 1 × ι => (evalP v).hom (V p.2))
    (w:=fun p : Fin 1 × ι => U p.2) (fun p => hu p.2) _

def plateau (ι J : Type) [Fintype ι] [DecidableEq ι] (hs : 0 < s₀) :
    Plateau (A:=R ι J) (region ι J 0) (region ι J s₀) where
  u := (fromWidth ι J).hom (Input.χ ι hs)
  outer p := Input.support ι hs le_rfl p.β
  inner := by
    intro f h
    apply Subtype.ext; funext p
    apply Subtype.ext; funext x
    change Width.ev p.β x (Input.χ ι hs).val * Smooth.value x (f.val p) = Smooth.value x (f.val p)
    obtain ⟨r,hr,e⟩ := Input.neighborhood ι hs p.β
    by_cases hx : dist x 0 ≤ r
    · rw [e x hx,one_mul]
    · have e' : Smooth.value x (f.val p) = 0 :=
        h p x (by simpa using hr.trans (lt_of_not_ge hx))
      rw [e',mul_zero]

def both (U V : Vec ι J) : Args ι J 2 := fun p => if p.1 = 0 then U p.2 else V p.2

lemma eval_left (U V : Vec ι J) :
    (evalP (both U V)).hom ∘ raw ι (0:Fin 2) = U := by
  funext i;rw [Function.comp_apply,evalP_raw];rfl

lemma eval_right (U V : Vec ι J) :
    (evalP (both U V)).hom ∘ raw ι (1:Fin 2) = V := by
  funext i;rw [Function.comp_apply,evalP_raw];rfl

lemma eval_inner (hs : 0 < s₀) {U V : Vec ι J}
    (hu : ∀ i, U i ∈ region ι J 0) (hv : ∀ i, V i ∈ region ι J 0) (ts : Terms) :
    (evalP (both U V)).hom ∘ inner ι hs ts =
      merge (chart ι J) (time ι J^4) ts U V := by
  rw [inner,(evalP (both U V)).insert_map,RingHom.map_pow,evalP_X,evalP_cut,eval_left,eval_right]
  exact insert_inner (plateau ι J hs) (region_stable ι J 0) _ hu hv ts

end HaefligerThurston.Evaluation.Slots
