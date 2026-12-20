import HigherRealBarArguments

/-! The normalized argument groups have actual differential substitutions
of arbitrary arity. Composition is checked on the full polynomial algebra
before and after the choice of representatives. -/

noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity.Precision
open Polynomial Hopf
attribute [local instance] Slots.coeffRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j r t n : ℕ} {P : Precision}
    (x : Fin j → P.Arg ι r)

def φ := (sub 0 (P.vars x)).ext

lemma φ_X : (φ x).hom X = X := Poly.Sub.ext_X _

lemma φ_C (a : A ι j) :
    (φ x).hom (C a) = (substitute (coefficients ι r) (P.vars x)).hom a :=
  Poly.Sub.ext_C _ _

lemma φ_raw (a : Fin j) (i : ι) :
    (φ x).hom (raw ι a i) = P.pick (x a) i := by
  rw [raw,φ_C,substitute_X,multi_zero];rfl

lemma φ_cut : (φ x).hom (cut ι j P.pos) = cut ι r P.pos := by
  rw [cut,φ_C,substitute_C]
  rfl

lemma φ_coeff : (φ x).comp (coefficients ι j) = coefficients ι r := by
  have h : ((φ x).comp (coefficients ι j)).hom = (coefficients ι r).hom := by
    apply RingHom.ext
    intro a
    change (φ x).hom (C (MvPolynomial.C a)) = _
    rw [φ_C,substitute_C]
  exact DiffMap.mk.injEq _ _ _ _ _ _ |>.mpr h

lemma φ_cong {a b : (A ι j)[X]} (h : Cong X n a b) :
    Cong X n ((φ x).hom a) ((φ x).hom b) := by
  have he := h.map (B:=(A ι r)[X]) (φ x).hom
  rw [φ_X] at he
  exact he

def replaceArg (v : P.Arg ι j) : P.Arg ι r := P.arg ((φ x).hom ∘ P.pick v)

lemma replace_arg (v : Vector ι j) :
    replaceArg x (P.arg v) = P.arg ((φ x).hom ∘ v) :=
  P.same.mpr (fun i => φ_cong x (P.pick_arg v i))

def replace : P.Arg ι j →* P.Arg ι r :=
  MonoidHom.mk' (replaceArg x) (by
    intro a b
    rw [←P.arg_pick a,←P.arg_pick b,arg_mul,replace_arg,replace_arg,replace_arg,arg_mul]
    unfold combine
    rw [(φ x).insert_map,RingHom.map_pow,φ_X,φ_cut])

lemma replace_tuple : replace x ∘ P.tuple j ι = x := by
  funext i
  change replaceArg x (P.arg (raw ι i)) = x i
  rw [replace_arg]
  have h : (φ x).hom ∘ raw ι i = P.pick (x i) := funext (φ_raw x i)
  rw [h,P.arg_pick]

lemma after_sub (V : Substitution ι t j) :
    (φ x).hom.comp (sub 0 V).ext.hom =
    (sub 0 ((φ x).hom ∘ V)).ext.hom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,Poly.Sub.ext_C,Poly.Sub.ext_C]
    have h := Evaluation.chain (ι:=ι) (J:=Fin t × ι) (A:=Width.Ring ι)
      (B:=Polynomial (A ι j)) (H:=Polynomial (A ι r)) (C₀:=Width.chart ι)
      (D:=Poly.poly (D ι j)) (E:=Poly.poly (D ι r))
      (coefficients ι j) (φ x) V
    rw [φ_coeff] at h
    exact DFunLike.congr_fun h a
  · rw [RingHom.comp_apply,Poly.Sub.ext_X,φ_X,Poly.Sub.ext_X]

lemma φ_comp (y : Fin t → P.Arg ι j) (v : (A ι t)[X]) :
    Cong X P.H ((φ x).hom ((φ y).hom v)) ((φ (replace x ∘ y)).hom v) := by
  have h : Close X P.H ((φ x).hom ∘ P.vars y) (P.vars (replace x ∘ y)) := by
    rintro ⟨a,i⟩
    exact (P.pick_arg ((φ x).hom ∘ P.pick (y a)) i).symm
  change Cong _ _ ((φ x).hom.comp (sub 0 (P.vars y)).ext.hom _ ) _
  rw [after_sub]
  exact ext_congr 0 h v

lemma replace_comp (y : Fin t → P.Arg ι j) :
    (replace x).comp (replace y) = replace (replace x ∘ y) := by
  apply MonoidHom.ext
  intro v
  change replaceArg x (P.arg ((φ y).hom ∘ P.pick v)) = _
  rw [replace_arg]
  exact P.same.mpr (fun i => φ_comp x y (P.pick v i))

end HaefligerThurston.Evaluation.Slots.Arity.Precision
