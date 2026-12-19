import EvaluationAllMatches
/-!
# Differential substitutions of arbitrary arity, with both band changes

Arbitrary polynomials in T may be substituted for the jet generators.
The proof keeps the first and second cutoffs independent. A lower cutoff
in the target loses only the discarded coefficients.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity
open Hopf Polynomial
attribute [local instance] Slots.coeffRing
variable {ι J : Type} [Fintype ι] [DecidableEq ι]
  {j r a b N M : ℕ} {s t : ℝ}

abbrev Substitution (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) :=
  Fin j × ι → (A ι r)[X]

def sub (s : ℝ) (V : Substitution ι j r) :
    Poly.Sub (D ι j) (D ι r) (I ι j s) (I ι r s) where
  φ := substitute (coefficients ι r) V
  support _ h := Evaluation.support (coefficients ι r) _
    (I:=Width.ideal ι s) (K:=Ideal.map C (I ι r s)) (fun _ ha =>
      Ideal.mem_map_of_mem C (Ideal.mem_map_of_mem MvPolynomial.C ha)) h

def transition (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) (hs : 0 ≤ s) (h : s<t)
    (hd : b ≤ a) (hu : M ≤ N) : Jet ι j s a N →ₗ⁅ℚ⁆ Jet ι j t b M :=
  Sharp.projected ((Width.system ι).inclusion (Fin j × ι) hs h) hd hu

def send (hs : 0 ≤ s) (h : s<t) (hd : b ≤ a) (hu : M ≤ N) (V : Substitution ι j r) :
    Jet ι j s a N →ₗ⁅ℚ⁆ Jet ι r t b M :=
  (transition ι r hs h hd hu).comp ((sub s V).lift (S ι j s) (S ι r s) a N)

lemma spec (hs : 0 ≤ s) (h : s<t) (hd : b ≤ a) (hu : M ≤ N) (V : Substitution ι j r)
    (x : Jet ι j s a N) :
    Close (X : (A ι r)[X]) M (packed ι r t b M (send hs h hd hu V x))
      ((sub s V).ext.hom ∘ packed ι j s a N x) := by
  have he := (sub s V).lift_spec (S ι j s) (S ι r s) x
  have h' := Poly.projected (S ι r t) (S ι r s)
    ((Width.system ι).jcollar (Fin r × ι) hs h).sub hd hu
    ((sub s V).lift (S ι j s) (S ι r s) a N x)
  exact fun i => (h' i).trans ((he i).weaken hu)

set_option maxHeartbeats 500000 in
lemma after (s : ℝ) (v : Args ι J r) (V : Substitution ι j r) :
    (evalP v).hom.comp (sub s V).ext.hom = (evalP ((evalP v).hom ∘ V)).hom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,Poly.Sub.ext_C,evalP_C]
    have e := Evaluation.chain (ι:=ι) (J:=Fin j × ι) (A:=Width.Ring ι)
      (B:=Polynomial (A ι r)) (H:=R ι J) (C₀:=Width.chart ι)
      (D:=Poly.poly (D ι r)) (E:=chart ι J) (coefficients ι r) (evalP v) V
    rw [coeff_after_eval] at e
    exact DFunLike.congr_fun e a
  · rw [RingHom.comp_apply,Poly.Sub.ext_X,evalP_X,evalP_X]

theorem gen_send (hs : 0 ≤ s) (h : s<t) (hd : b ≤ a) (hu : M ≤ N)
    (v : Args ι J r) (V : Substitution ι j r) (u : Args ι J j)
    (he : Close (time ι J) M ((evalP v).hom ∘ V) u) (x : Jet ι j s a N) :
    Close (time ι J) M (gen t b M v (send hs h hd hu V x)) (gen s a N u x) := by
  intro i
  have h' := (spec hs h hd hu V x i).map (B:=R ι J) (evalP v).hom
  rw [evalP_X] at h'
  apply h'.trans
  rw [Function.comp_apply,← RingHom.comp_apply,after]
  exact evalP_close he _

theorem word_send (hs : 0 ≤ s) (h : s<t) (ht : t ≤ 1) (hb : 1 ≤ b)
    (hd : b ≤ a) (hu : M ≤ N) (v : Args ι J r) (V : Substitution ι j r) (u : Args ι J j)
    (he : Close (time ι J) M ((evalP v).hom ∘ V) u) (w : FreeGroup (Jet ι j s a N)) :
    Error M
      (actual ((alphabet ht hb M v).word (existence ι) (FreeGroup.map (send hs h hd hu V) w)))
      (actual ((alphabet (h.le.trans ht) (hb.trans hd) N u).word (existence ι) w)) :=
  (alphabet ht hb M v).match_word (alphabet (h.le.trans ht) (hb.trans hd) N u) (existence ι)
    hu ((bch N).down hu) (assoc ι hb ((bch N).down hu)) (assoc ι (hb.trans hd) (bch N))
    _ (gen_send hs h hd hu v V u he) w

end HaefligerThurston.Evaluation.Slots.Arity
