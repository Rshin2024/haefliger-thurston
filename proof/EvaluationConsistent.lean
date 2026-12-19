import EvaluationResult
/-!
# The unary rule depends only on its one actual input

The coefficient ring is indexed by tuples of arbitrary arity. The
pointwise formula for a rendered unary letter is nevertheless independent
of the ambient arity and of all auxiliary data once the two scales and the
actual input map have been fixed.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf Smooth
variable {ι J K' : Type} [Fintype ι] [DecidableEq ι]
  {p : Data ι J} {q : Data ι K'} {D N n : ℕ}

lemma time_val (p : Data ι J) : (atData p).hom (time ι J) = K ι p.t.val := rfl

lemma coordinate_det {U : Vec ι J} {V : Vec ι K'} (ht : p.t = q.t)
    (he : points (translate D U) p = points (translate D V) q) :
    (atData p).hom ∘ U = (atData q).hom ∘ V := by
  funext i;apply Subtype.ext;funext x
  have e := congrArg (fun a : Space ι => a i) (congrFun he x)
  unfold points at e
  simp only [translate_value, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    vector_value,ht] at e
  exact mul_left_cancel₀ (pow_pos q.t.property.1 D).ne' (add_left_cancel e)

lemma normalize_det {U : Vec ι J} {V : Vec ι K'} (ht : p.t = q.t)
    (he : points (translate D U) p = points (translate D V) q) (n : ℕ) :
    (atData p).hom ∘ normalize D n U = (atData q).hom ∘ normalize D n V := by
  rw [normalize,normalize, (atData p).log_map,(atData q).log_map,
    RingHom.map_pow,RingHom.map_pow,time_val,time_val,coordinate_det ht he,ht]

lemma Motion.perm_det {Φ : Motion ι J D} {Ψ : Motion ι K' D} (ht : p.t = q.t)
    (he : (atData p).hom ∘ Φ.X = (atData q).hom ∘ Ψ.X) :
    Φ.perm p = Ψ.perm q := by
  apply Equiv.ext; intro x
  have hd (s : ℝ) : HasDerivAt (fun u => (Ψ.path q).map u x)
      ((-(p.t.val^D)) • vector ((atData p).hom ∘ Φ.X) ((Ψ.path q).map s x)) s := by
    rw [he,ht]
    exact (Ψ.path q).velocity _ _
  have h := (Φ.path p).unique (Φ.supported p) hd
  rw [(Ψ.path q).start] at h
  exact congrFun h 1

namespace Alphabet
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℝ}
  {P : Alphabet ι J L s n} {Q : Alphabet ι K' L s n} (E : Existence ι)

lemma word_det (ht : p.t = q.t)
    (he : ∀ x, (atData p).hom ∘ P.gen x = (atData q).hom ∘ Q.gen x)
    (w : FreeGroup L) : P.word E w p = Q.word E w q := by
  have letter (x : L) : P.render E x p = Q.render E x q := by
    apply Motion.perm_det ht
    have hu := he x
    rw [P.restore,Q.restore] at hu
    funext i; apply Subtype.ext;funext y
    have hv := congrArg (fun u : Fun ι => value y u) (congrFun hu i)
    change p.t.val * value y ((P.divided x i).val p) =
      q.t.val * value y ((Q.divided x i).val q) at hv
    rw [ht] at hv
    exact mul_left_cancel₀ q.t.property.1.ne' hv
  unfold word
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one,map_one];rfl
  | of x => rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of];exact letter x
  | inv_of x hx => rw [map_inv,map_inv,Pi.inv_apply,Pi.inv_apply,hx]
  | mul u v hu hv => rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,hu,hv]

end Alphabet

namespace Slots
open Polynomial
attribute [local instance] coeffRing
variable {j a : ℕ} {s : ℝ}

lemma data_formula (v : Args ι J j) (p : Data ι J) :
    (atData p).hom.comp (evalP v).hom =
      (Poly.extend (evaluate p.β ((atData p).hom ∘ v)) (K_flat p.t.val)).hom := by
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,evalP_C,Poly.extend_C]
    exact DFunLike.congr_fun (actual_substitution p v) c
  · rw [RingHom.comp_apply,evalP_X,Poly.extend_X,time_val]

lemma data_det {v : Args ι J j} {w : Args ι K' j} (ht : p.t = q.t) (hb : p.β=q.β)
    (he : (atData p).hom ∘ v = (atData q).hom ∘ w)
    (x : Jet ι j s a N) :
    (atData p).hom ∘ gen s a N v x = (atData q).hom ∘ gen s a N w x := by
  have e : (atData p).hom.comp (evalP v).hom = (atData q).hom.comp (evalP w).hom := by
    rw [data_formula,data_formula,hb,ht,he]
  exact funext fun i => DFunLike.congr_fun e (packed ι j s a N x i)

theorem unary_det (hs : s ≤ 1) {U : Vec ι J} {V : Vec ι K'} (ht : p.t = q.t)
    (hb : p.β = q.β) (he : points (translate 4 U) p = points (translate 4 V) q)
    (w : FreeGroup (Single ι s N)) :
    (letter hs N U).word (existence ι) w p = (letter hs N V).word (existence ι) w q := by
  apply Alphabet.word_det _ ht
  intro x
  exact data_det (v:=oneArg (normalize 4 N U)) (w:=oneArg (normalize 4 N V)) ht hb
    (funext fun a => congrFun (normalize_det ht he N) a.2) x

end Slots
end HaefligerThurston.Evaluation
