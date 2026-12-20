import HigherRealRatGroup

/-! Group coefficients carrying an extra linear argument. A basis is
used only to pick primitives linearly, never to define the maps. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Homogeneous WeightedCE Hopf

variable {G X A B U : Type} [Group G] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup U] [Module ℚ U] {n : ℕ}

def after (U : Type) [AddCommGroup U] [Module ℚ U] (l : A →ₗ[ℚ] B) :
    (U →ₗ[ℚ] A) →ₗ[ℚ] U →ₗ[ℚ] B where
  toFun f := l.comp f
  map_add' f g := LinearMap.ext fun x => map_add l (f x) (g x)
  map_smul' c f := LinearMap.ext fun x => map_smul l c (f x)

def before (A : Type) [AddCommGroup A] [Module ℚ A] (l : U →ₗ[ℚ] B) :
    (B →ₗ[ℚ] A) →ₗ[ℚ] U →ₗ[ℚ] A where
  toFun f := f.comp l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma δ_eval (f : C X (U →ₗ[ℚ] A) n) (v : Vec X (n+1)) (z : U) :
    δ f v z = δ (fun w => f w z) v :=
  congrFun (δ_post (LinearMap.applyₗ z) f).symm v

namespace Motion
variable (T : Motion G A)

def values (U : Type) [AddCommGroup U] [Module ℚ U] : Motion G (U →ₗ[ℚ] A) where
  tr g := after U (T.tr g)
  unit _ := LinearMap.ext fun _ => T.unit _
  mul _ _ _ := LinearMap.ext fun _ => T.mul _ _ _

lemma values_apply (g : G) (f : U →ₗ[ℚ] A) (z : U) :
    (T.values U).tr g f z = T.tr g (f z) := rfl

variable {T}
lemma values_acyclic (h : T.Acyclic n) (U : Type) [AddCommGroup U] [Module ℚ U] :
    (T.values U).Acyclic n := by
  intro f hf hc
  have he (x : U) : T.Exact (fun v => f v x) := by
    apply h
    · intro g;ext v
      exact DFunLike.congr_fun (hf.eval g v) x
    · ext v;rw [← δ_eval,hc];rfl
  choose b hb db using he
  let e := Module.Free.chooseBasis ℚ U
  let y : C G (U →ₗ[ℚ] A) n := fun v => e.constr ℚ (fun i => b (e i) v)
  have hy (v) (i) : y v (e i) = b (e i) v := by simp [y]
  refine ⟨y,?_,?_⟩
  · intro g;funext v;apply e.ext;intro i
    rw [move_apply,values_apply,hy,hy]
    exact hb _ |>.eval g _
  · funext v;apply e.ext;intro i
    rw [δ_eval]
    simp only [hy,db]

lemma Equivariant.precompose {f : C G (U →ₗ[ℚ] A) n}
    (h : (T.values U).Equivariant f) (u : B →ₗ[ℚ] U) :
    (T.values B).Equivariant (post (before A u) f) := by
  intro g;funext v
  exact congrArg (before A u) (h.eval g v)

end Motion

namespace Double
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
  {ts : Terms} {ha : AssociativeOn ts L} {p q : ℕ}

abbrev Forms (L : Type) [LieRing L] [LieAlgebra ℚ L] := Form L (P L)
abbrev Cell (ha : AssociativeOn ts L) (p : ℕ) := C (GroupOf ha) (Forms L) p
abbrev coeffs (ha : AssociativeOn ts L) := (action ha).values (E L)
def Row (q : ℕ) (f : Cell ha p) := ∀ v, Only q (f v)

omit [FiniteDimensional ℚ L] in
lemma Row.sub {f b : Cell ha p} (h : Row q f) (k : Row q b) : Row q (f-b) :=
  fun v => (h v).sub (k v)

omit [FiniteDimensional ℚ L] in
lemma Row.δ {f : Cell ha p} (h : Row q f) : Row q (Homogeneous.δ f) := by
  intro v n hn z hz
  rw [δ_eval,show (fun w => f w z) = 0 from funext fun w => h w n hn z hz,map_zero]
  rfl

lemma Row.differential {f : Cell ha p} (h : Row q f) : Row (q+1) (post (D (ρ ts)) f) :=
  fun v => (h v).differential _

theorem horizontal [LieRing.IsNilpotent L] {f : Cell ha (p+2)}
    (he : (coeffs ha).Equivariant f) (hr : Row q f) (hc : δ f = 0) :
    ∃ b : Cell ha (p+1), (coeffs ha).Equivariant b ∧ Row q b ∧ δ b = f := by
  obtain ⟨b,hb,db⟩ := Motion.values_acyclic (group_acyclic ha p) (E L) f he hc
  refine ⟨_,hb.precompose (grade q), fun v => only_grade _ _, ?_⟩
  rw [δ_post,db]
  exact funext fun v => (hr v).project

end Double
end HaefligerThurston.RationalCE
