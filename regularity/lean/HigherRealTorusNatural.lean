import HigherRealTorusArguments

/-! Arbitrary-arity naturality and composition. Only the lower-order
stage bands require the composition law on representatives. -/

noncomputable section
namespace HaefligerThurston.TorusJets.Precision
open Prefix.Phase Evaluation Hopf Polynomial
attribute [local instance] coeffRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j r t : ℕ}
  {b : Frame ι} {P : Precision} (x : Fin j → P.Arg b r)

def vars (x : Fin j → P.Arg b r) : Labels ι j → CoeffAt ι r :=
  fun a => P.pick (x a.1) a.2

lemma vars_per (a : Labels ι j) : Per b (vars x a) := P.pick_per _ _

def replace (x : Fin j → P.Arg b r) : P.Arg b j →* P.Arg b r := P.top.send (vars_per x)

lemma subst_raw (a : Fin j) (i : ι) : (subst (vars x)).hom (raw ι a i) = P.pick (x a) i := by
  rw [raw,subst_C,substitute_X,multi_zero];rfl

theorem generators : replace x ∘ P.tuple b j = x := by
  funext a
  apply P.top.ext
  intro i
  apply (P.top.send_spec (vars_per x) (P.tuple b j a) i).trans
  rw [Function.comp_apply,P.tuple_spec,map_mul,map_pow,subst_X,subst_raw,← P.scaled]

lemma normalized_subst (y : P.Arg b j) :
    Close X P.T (P.pick (replace x y)) ((subst (vars x)).hom ∘ P.pick y) := by
  intro i
  apply P.cancel
  have e := P.top.send_spec (vars_per x) y i
  rw [P.scaled,Function.comp_apply,P.scaled,map_mul,map_pow,subst_X] at e
  exact e

lemma composite (y : Fin t → P.Arg b j) (u : CoeffAt ι t) :
    Cong X P.T ((subst (vars x)).hom ((subst (vars y)).hom u))
      ((subst (vars (replace x ∘ y))).hom u) := by
  rw [← RingHom.comp_apply,subst_comp]
  apply subst_close
  rintro ⟨a,i⟩
  exact (normalized_subst x (y a) i).symm

namespace Level
variable (B : P.Level)

def input (b : Frame ι) (j : ℕ) : P.Arg b j →* B.G b j := B.from_top.step b j

lemma input_spec (y : P.Arg b j) :
    Close X B.N (B.packed (B.input b j y)) (P.top.packed y) := B.from_top.spec y

lemma input_natural (x : Fin j → P.Arg b r) :
    (B.send (vars_per x)).comp (B.input b j) = (B.input b r).comp (replace x) :=
  B.from_top.natural _

lemma compose (h : B.N ≤ P.T) (x : Fin j → P.Arg b r) (y : Fin t → P.Arg b j) :
    (B.send (vars_per x)).comp (B.send (vars_per y)) =
      B.send (vars_per (replace x ∘ y)) := by
  apply MonoidHom.ext
  intro v;apply B.ext;intro i
  exact (B.send_spec (vars_per x) _ i).trans
    ((subst_cong (vars x) (B.send_spec (vars_per y) v i)).trans
      (((composite x y (B.packed v i)).weaken h).trans (B.send_spec _ v i).symm))

lemma Later.input_step {B C : P.Level} (h : B.Later C) (b : Frame ι) (j : ℕ) :
    (h.step b j).comp (B.input b j) = C.input b j :=
  B.from_top.comp h C.from_top b j

end Level

structure Ladder (P : Precision) where
  level : ℕ → P.Level
  high : ∀ i, (level i).N ≤ P.T
  next : ∀ i, (level i).Later (level (i+1))

def Ladder.tower (S : Ladder P) (b : Frame ι) : IntegralBar.Tower where
  X := P.Arg b
  G i := (S.level i).G b
  raw j := P.tuple b j
  input i := (S.level i).input b
  step i := (S.next i).step b
  replace := replace
  send i _ _ x := (S.level i).send (vars_per x)
  generators := generators
  input_natural i := (S.level i).input_natural
  compose i := (S.level i).compose (S.high i)
  input_step i := (S.next i).input_step b
  send_step i _ _ x := (S.next i).natural (vars_per x)

end HaefligerThurston.TorusJets.Precision
