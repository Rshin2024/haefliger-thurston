import HigherRealTorusEst

/-! A letter depends only on its actual input maps and the specified
time. In particular the same letter on a face can be evaluated using
a fresh normalized tuple in that smaller arity. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Evaluation Polynomial AffinePlot.Sheets
attribute [local instance] TorusJets.coeffRing

variable {ι J K' I : Type} [Fintype ι] [DecidableEq ι]
  {p : Data ι J} {q : Data ι K'} {j d : ℕ}
  {P : TorusJets.Precision} {B : P.Level}

lemma eval_det {u : I → R ι J} {v : I → R ι K'} (ht : p.t = q.t)
    (he : (atData p).hom ∘ u = (atData q).hom ∘ v) :
    (atData p).hom.comp (evalP u).hom = (atData q).hom.comp (evalP v).hom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,evalP_C,evalP_C,
      ← RingHom.comp_apply,← RingHom.comp_apply,Evaluation.chain,Evaluation.chain,he]
    rfl
  · rw [RingHom.comp_apply,RingHom.comp_apply,evalP_X,evalP_X]
    change K ι p.t.val = K ι q.t.val
    rw [ht]

lemma slot_det {U : Vec ι J} {V : Vec ι K'} (ht : p.t = q.t)
    (he : points (translate d U) p = points (translate d V) q) :
    (atData p).hom ∘ U = (atData q).hom ∘ V := by
  funext i;apply Subtype.ext;funext x
  have e := congrArg (fun a : Space ι => a i) (congrFun he x)
  unfold points at e
  simp only [translate_value,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    vector_value,ht] at e
  exact mul_left_cancel₀ (pow_pos q.t.property.1 d).ne' (add_left_cancel e)

lemma normalize_det {U : Vec ι J} {V : Vec ι K'} (ht : p.t = q.t)
    (he : points (translate d U) p = points (translate d V) q) (n : ℕ) :
    (atData p).hom ∘ normalize d n U = (atData q).hom ∘ normalize d n V := by
  rw [normalize,normalize,(atData p).log_map,(atData q).log_map,
    at_time,at_time,slot_det ht he,ht]

lemma output_det {F : Motion ι J 1} {G : Motion ι K' 1} (ht : p.t = q.t)
    (he : (atData p).hom ∘ F.generator = (atData q).hom ∘ G.generator) :
    F.out p = G.out q := by
  have hx : (atData p).hom ∘ F.X = (atData q).hom ∘ G.X := by
    funext i;apply Subtype.ext;funext x
    have h := congrArg (fun f : Fun ι => value x f) (congrFun he i)
    simp only [Function.comp_apply,Motion.generator,pow_one,map_mul] at h
    change p.t.val * value x ((atData p).hom (F.X i)) =
      q.t.val * value x ((atData q).hom (G.X i)) at h
    rw [ht] at h
    exact mul_left_cancel₀ q.t.property.1.ne' h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change Prefix.Torus.wind (vector ((atData p).hom ∘ F.X)) (p.t.val^1) x =
    Prefix.Torus.wind (vector ((atData q).hom ∘ G.X)) (q.t.val^1) x
  rw [hx,ht]

namespace Tuple
variable (U : Tuple ι J j)

def actual (d : ℕ) (p : Data ι J) (i : Fin j) : Space ι → Space ι :=
  points (translate d (U.slot i)) p

lemma actual_equiv (d : ℕ) (p : Data ι J) (i : Fin j) : Equivariant (U.actual d p i) := by
  intro v x
  unfold actual points
  rw [translate_value,translate_value,((U.per i).regular p).per v,add_assoc]

lemma det (V : Tuple ι K' j) (ht : p.t = q.t) (he : U.actual P.d p = V.actual P.d q)
    (x : B.G (standard ι) j) : (U.move x).out p = (V.move x).out q := by
  apply output_det ht
  rw [U.move_generator,V.move_generator,field,field,← Function.comp_assoc,← Function.comp_assoc]
  have hu : (atData p).hom ∘ U.args P = (atData q).hom ∘ V.args P :=
    funext fun a => congrFun (normalize_det ht (congrFun he a.1) P.T) a.2
  exact congrArg (fun f : TorusJets.CoeffAt ι j →+* Fun ι => f ∘ B.packed x) (eval_det ht hu)

end Tuple
end HaefligerThurston.TorusCalc
