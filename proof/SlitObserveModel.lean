import SlitSmooth

/-!
# Based simplicial observations and the actual smooth tail

The unrestricted model of observations on a quotient is used only
to test equality of labeled chains. Surjectivity onto all observations
in the quotient is not assumed.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open AffinePlot Placement.Linear

variable {I G H E : Type} [Group G] [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {a : Weight I} {n m k : ℕ}

structure Observations (I G : Type) [Group G] where
  accepts : ∀ n : ℕ, (Choice I n → G) → Prop
  one : ∀ n, accepts n (fun _ => 1)
  right : ∀ {n f}, accepts n f → ∀ g, accepts n (fun t => f t * g)
  pull : ∀ {n f}, accepts n f → ∀ {m} (v : Fin (m+1) → Point n),
    accepts m (fun t => f (pullChoice v t))

def unconstrained (I G : Type) [Group G] : Observations I G where
  accepts _ _ := True
  one _ := trivial
  right _ _ := trivial
  pull := fun {_ _} _ {_} _ => trivial

def Medium.observations (X : Medium a E) : Observations I X.val where
  accepts _ f := SmoothFamily (fun t => (f t).val)
  one _ := SmoothFamily.constant 1
  right h g := SmoothFamily.right h g.val
  pull := fun {_ _} h {_} v => SmoothFamily.pull h v

namespace Observations

variable (X : Observations I G)

structure Label (n : ℕ) where
  val : Choice I n → G
  good : X.accepts n val
  based : val (fun _ => last n) = 1

namespace Label

variable {X} {f g : Choice I n → G}

@[ext] lemma ext {x y : X.Label n} (h : ∀ t, x.val t = y.val t) : x = y := by
  cases x;cases y;congr
  exact funext h

def basedAt (X : Observations I G) (f : Choice I n → G) (h : X.accepts n f) :
    X.Label n where
  val t := f t * (f (fun _ => last n))⁻¹
  good := X.right h _
  based := mul_inv_cancel _

lemma based_eq {h : X.accepts n f} {k : X.accepts n g} (u : G)
    (he : ∀ t, f t = g t * u) : basedAt X f h = basedAt X g k := by
  apply ext
  intro t
  change f t * _ = g t * (g _)⁻¹
  simp only [he,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

lemma based_self (x : X.Label n) : basedAt X x.val x.good = x := by
  apply ext
  intro t
  simp only [basedAt,x.based,inv_one,mul_one]

def base (X : Observations I G) (n : ℕ) : X.Label n :=
  ⟨fun _ => 1,X.one _,rfl⟩

lemma vertex (x : X.Label 0) : x = base X 0 := by
  apply ext
  intro t
  rw [show t = fun _ => last 0 from funext (fun _ => only_point _),x.based]
  rfl

def restrict (x : X.Label n) (v : Fin (m+1) → Point n) : X.Label m :=
  basedAt X _ (X.pull x.good v)

lemma restricted (x : X.Label n) (v : Fin (m+1) → Point n) (t : Choice I m) :
    (x.restrict v).val t = x.val (pullChoice v t) * (x.val (fun _ => v (Fin.last m)))⁻¹ := by
  have e : pullChoice (I:=I) v (fun _ => last m) = (fun _ => v (Fin.last m)) :=
    funext fun _ => bary_corner _ _
  change _ * (x.val (pullChoice v _))⁻¹ = _
  rw [e]

lemma restrict_based (v : Fin (m+1) → Point n) (h : X.accepts n f) :
    (basedAt X f h).restrict v = basedAt X _ (X.pull h v) := by
  apply based_eq (f:=fun t => (basedAt X f h).val (pullChoice v t))
    (g:=fun t => f (pullChoice v t)) (f (fun _ => last n))⁻¹
  exact fun _ => rfl

lemma restrict_id (x : X.Label n) : x.restrict corner = x := by
  apply ext
  intro t
  have e : pullChoice corner t = t := funext fun _ => bary_identity _
  rw [restricted,e]
  change x.val t * (x.val (fun _ => last n))⁻¹ = _
  rw [x.based,inv_one,mul_one]

lemma restrict_base (v : Fin (m+1) → Point n) : (base X n).restrict v = base X m := by
  apply ext
  intro t
  rw [restricted]
  exact (mul_inv_cancel (1:G))

lemma restrict_comp (x : X.Label n) (u : Fin (m+1) → Point n) (v : Fin (k+1) → Point m) :
    (x.restrict u).restrict v = x.restrict (fun j => bary u (v j)) := by
  rw [show x.restrict u = basedAt X _ (X.pull x.good u) from rfl,restrict_based]
  apply based_eq (g:=fun t => x.val (pullChoice (fun j => bary u (v j)) t)) 1
  intro t
  have e : pullChoice u (pullChoice v t) = pullChoice (fun j => bary u (v j)) t :=
    funext fun _ => bary_comp _ _ _
  simp only [e,mul_one]

def vertices (x : X.Label n) (j : Fin (n+1)) := x.val (cornerAt I j)

lemma vertices_restrict (x : X.Label n) (v : Fin (m+1) → Fin (n+1)) :
    (x.restrict (corner ∘ v)).vertices =
      fun j => x.vertices (v j) * (x.vertices (v (Fin.last m)))⁻¹ := by
  funext j
  rw [vertices,restricted]
  have e : pullChoice (corner ∘ v) (cornerAt I j) = cornerAt I (v j) :=
    funext fun _ => bary_corner _ _
  rw [e]
  rfl

end Label

abbrev model : Model where
  obj n := X.Label n
  base := Label.base X
  vertex := Label.vertex
  pull x v := x.restrict (corner ∘ v)
  identity x := x.restrict_id
  base_pull _ := Label.restrict_base _
  comp x u v := by
    rw [Label.restrict_comp]
    simp only [Function.comp_def,bary_corner]

def project (φ : G →* H) : Model.Map X.model (unconstrained I H).model where
  f x := ⟨φ ∘ x.val,trivial,by rw [Function.comp_apply,x.based,map_one]⟩
  based _ := Label.ext (fun _ => map_one _)
  pull x v := by
    apply Label.ext
    intro t
    change φ (x.val (pullChoice (corner ∘ v) t) * (x.val _)⁻¹) =
      φ (x.val _) * (φ (x.val _))⁻¹
    rw [map_mul,map_inv]

end Observations

abbrev Medium.model (X : Medium a E) := X.observations.model
abbrev Medium.Plot (X : Medium a E) := X.observations.Label

end HaefligerThurston.ThinArray.Slit
