import HigherRealRatValues

/-! The double complex and its functoriality. The horizontal differential
is homogeneous deletion. The vertical one is the Cartan differential. -/

noncomputable section
namespace HaefligerThurston.RationalCE.Double
open Homogeneous WeightedCE Hopf

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]
  {ts : Terms} {ha : AssociativeOn ts L} {hb : AssociativeOn ts M} {p q : ℕ}

abbrev vert {ha : AssociativeOn ts L} :
    Cell ha p →ₗ[ℚ] Cell ha p := post (D (ρ ts))

lemma vert_apply (f : Cell ha p) (v : Vec (GroupOf ha) p) : vert f v = D (ρ ts) (f v) := rfl

lemma commute (f : Cell ha p) : δ (vert f) = vert (δ f) := δ_post _ _

lemma square (ht : Normalized ts) (f : Cell ha p) : vert (vert f) = 0 :=
  funext fun v => D_sq (acts ht ha) (f v)

lemma vert_move (g : GroupOf ha) (b : Forms L) :
    D (ρ ts) ((coeffs ha).tr g b) = (coeffs ha).tr g (D (ρ ts) b) :=
  D_coeff (left ts g.log) (ρ_left ha g.log) b

lemma vert_equiv {f : Cell ha p} (h : (coeffs ha).Equivariant f) :
    (coeffs ha).Equivariant (vert f) := by
  intro g;funext v
  rw [Motion.move_apply,vert_apply,← vert_move,h.eval];rfl

theorem vertical [LieRing.IsNilpotent L] (ht : Normalized ts) {f : Cell ha (p+1)}
    (he : (coeffs ha).Equivariant f) (hr : Row (q+1) f) (hc : vert f = 0) :
    ∃ b : Cell ha (p+1), (coeffs ha).Equivariant b ∧ Row q b ∧ vert b = f := by
  choose b hb db using fun v => exact_form ht ha (hr v) (congrFun hc v)
  refine ⟨_,(coeffs ha).equiv_normalize b,?_,?_⟩
  · intro v
    exact (hb _).post ((action ha).tr (v 0)⁻¹)
  · funext v
    rw [vert_apply,Motion.normalize,vert_move,db,he.eval]

abbrev send (ha : AssociativeOn ts L) (hb : AssociativeOn ts M) (u : L →ₗ⁅ℚ⁆ M) :=
  (Exp.stage ha).map (Exp.stage hb) u

def liftForm (u : L →ₗ⁅ℚ⁆ M) : Forms M →ₗ[ℚ] Forms L :=
  carry u.toLinearMap (change (IsMap.lin u.toLinearMap))

def transport (ha : AssociativeOn ts L) {hb : AssociativeOn ts M} (u : L →ₗ⁅ℚ⁆ M)
    (f : Cell hb p) : Cell ha p := post (liftForm u) (pull (send ha hb u) f)

omit [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] in
lemma transport_apply (ha : AssociativeOn ts L) (u : L →ₗ⁅ℚ⁆ M) (f : Cell hb p)
    (v : Vec (GroupOf ha) p) : transport ha u f v = liftForm u (f (send ha hb u ∘ v)) := rfl

omit [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] in
lemma δ_transport (ha : AssociativeOn ts L) (u : L →ₗ⁅ℚ⁆ M) (f : Cell hb p) :
    δ (transport ha u f) = transport ha u (δ f) := by
  rw [transport,δ_post,δ_pull];rfl

omit [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] in
lemma Row.transport (ha : AssociativeOn ts L) (u : L →ₗ⁅ℚ⁆ M) {f : Cell hb p}
    (h : Row q f) : Row q (Double.transport ha u f) := fun _ =>
  (h _).carry _ _

lemma vert_transport (ha : AssociativeOn ts L) (u : L →ₗ⁅ℚ⁆ M) (f : Cell hb p) :
    vert (transport ha u f) = transport ha u (vert f) :=
  funext fun v => D_carry u _ (ρ_map ts u) (f (send ha hb u ∘ v))

lemma liftForm_equiv (u : L →ₗ⁅ℚ⁆ M) (g : GroupOf ha) (b : Forms M) :
    (coeffs ha).tr g (liftForm u b) = liftForm u ((coeffs hb).tr (send ha hb u g) b) := by
  apply LinearMap.ext
  intro z;ext y
  exact congrArg (b (outer u.toLinearMap z)).val (law_hom u g.log y ts)

lemma equiv_transport (ha : AssociativeOn ts L) (u : L →ₗ⁅ℚ⁆ M) {f : Cell hb p}
    (h : (coeffs hb).Equivariant f) : (coeffs ha).Equivariant (transport ha u f) := by
  intro g;funext v
  have he : send ha hb u ∘ (Homogeneous.L g ∘ v) =
      Homogeneous.L (send ha hb u g) ∘ (send ha hb u ∘ v) :=
    funext fun i => map_mul _ _ _
  rw [Motion.move_apply,transport_apply,he,liftForm_equiv (hb:=hb),h.eval,transport_apply]

end HaefligerThurston.RationalCE.Double
