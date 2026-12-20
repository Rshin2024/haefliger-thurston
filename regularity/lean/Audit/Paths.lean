import Uniform.Question
import Uniform.Forget
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

/-! # The mapping property of the precise derivative path fiber

For every test space, a continuous map to the stated Framed space is the
same data as a map to the germ realization and a chosen homotopy of its
normal map to the distinguished vertex. The correspondence keeps the actual
homotopy, and is natural in the space and in the regularity.
-/
noncomputable section
namespace RegularityProfile.Audit
open scoped Topology unitInterval

universe u v

theorem path_derivative_continuous (R : Regularity) (n : ℕ) :
    Continuous (@derivative R n) := by
  rw [(isQuotientMap_quot_mk (r := @same R n)).continuous_iff]
  apply continuous_sigma_iff.mpr
  intro f
  exact continuousOn_iff_continuous_domRestrict.mp
    (f.property.1.continuousOn_fderiv_of_isOpen f.val.open_source (@one_le_degree R))

theorem path_differentiate_continuous (R : Regularity) (n k : ℕ) :
    Continuous (@differentiate R n k) := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (path_derivative_continuous R n).comp ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val.snd))

theorem path_normal_continuous (R : Regularity) (n : ℕ) :
    Continuous (@normal R n) := by
  rw [(isQuotientMap_quot_mk (r := Face (@germFace R n))).continuous_iff]
  apply continuous_sigma_iff.mpr
  intro k
  exact (continuous_quot_mk (r := Face (linearFace n))).comp
    ((continuous_sigmaMk («σ» := fun j => Δ j × LinearNerve n j) (i := k)).comp
    (continuous_fst.prodMk ((path_differentiate_continuous R n k).comp continuous_snd)))

def pathNormal (R : Regularity) (n : ℕ) : C(@BGamma R n, BGL n) :=
  ⟨@normal R n, path_normal_continuous R n⟩

def framedProjection (R : Regularity) (n : ℕ) : C(@Framed R n, @BGamma R n) :=
  ⟨fun z => z.val.1, continuous_subtype_val.fst⟩

/-- The witness is a Mathlib homotopy on the whole product I × X. -/
abbrev FramingData (R : Regularity) (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  Σ f : C(X, @BGamma R n), ContinuousMap.Homotopy
    ((pathNormal R n).comp f) (ContinuousMap.const X (vertex n))

variable {R S : Regularity} {n : ℕ} {X : Type u} [TopologicalSpace X]
  {Y : Type v} [TopologicalSpace Y]

/-- Extract the homotopy by evaluation. Only the time interval is required
to be locally compact. -/
def framedHomotopy (g : C(X, @Framed R n)) :
    ContinuousMap.Homotopy ((pathNormal R n).comp ((framedProjection R n).comp g))
      (ContinuousMap.const X (vertex n)) := by
  let paths : C(X, C(I,BGL n)) := ⟨fun x => (g x).val.2,
    continuous_subtype_val.snd.comp g.continuous⟩
  exact ⟨⟨fun t => paths.uncurry t.swap, paths.uncurry.continuous.comp continuous_swap⟩,
    fun x => (g x).property.1, fun x => (g x).property.2⟩

/-- Package a homotopy as a continuous family of paths by compact-open currying. -/
def realizeFraming (a : FramingData R n X) : C(X, @Framed R n) := by
  let H : C(X × I, BGL n) := ⟨fun z => a.2 z.swap,
    a.2.continuous_toFun.comp continuous_swap⟩
  exact ⟨fun x => ⟨(a.1 x, H.curry x), a.2.map_zero_left x, a.2.map_one_left x⟩,
    (a.1.continuous.prodMk H.curry.continuous).subtype_mk _⟩

/-- The path-fiber universal property, without quotienting the homotopies. -/
def framedEquiv (R : Regularity) (n : ℕ) (X : Type u) [TopologicalSpace X] :
    C(X, @Framed R n) ≃ FramingData R n X where
  toFun g := ⟨(framedProjection R n).comp g, framedHomotopy g⟩
  invFun := realizeFraming
  left_inv _ := rfl
  right_inv _ := rfl

theorem framedEquiv_projection (g : C(X, @Framed R n)) (x : X) :
    (framedEquiv R n X g).1 x = (g x).val.1 := rfl

theorem framedEquiv_path (g : C(X, @Framed R n)) (t : I) (x : X) :
    (framedEquiv R n X g).2 (t, x) = (g x).val.2 t := rfl

theorem framedEquiv_symm_path (a : FramingData R n X) (x : X) (t : I) :
    ((framedEquiv R n X).symm a x).val.2 t = a.2 (t,x) := rfl

/-- A map and its specified normal homotopy have a unique continuous lift
realizing those values, with no change to the homotopy parameter. -/
theorem existsUnique_framed (f : C(X, @BGamma R n))
    (H : ContinuousMap.Homotopy ((pathNormal R n).comp f) (ContinuousMap.const X (vertex n))) :
    ∃! g : C(X, @Framed R n), (∀ x, (g x).val.1 = f x) ∧
      ∀ x t, (g x).val.2 t = H (t,x) := by
  refine ⟨realizeFraming ⟨f,H⟩, ⟨fun _ => rfl,fun _ _ => rfl⟩, ?_⟩
  intro g hg
  exact ContinuousMap.ext fun x =>
    Subtype.ext (Prod.ext (hg.1 x) (ContinuousMap.ext (hg.2 x)))

/-- Existence alone amounts to nullhomotopy of the composite to the fixed vertex. -/
theorem lift_iff_homotopic (f : C(X, @BGamma R n)) :
    (∃ g : C(X, @Framed R n), (framedProjection R n).comp g = f) ↔
      ContinuousMap.Homotopic ((pathNormal R n).comp f) (ContinuousMap.const X (vertex n)) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨framedHomotopy g⟩
  · rintro ⟨H⟩
    exact ⟨realizeFraming ⟨f,H⟩, rfl⟩

/-- Pull back both data along a change of test space. -/
def precompFraming (u : C(Y,X)) (a : FramingData R n X) : FramingData R n Y :=
  ⟨a.1.comp u, ⟨⟨fun z => a.2 (z.1,u z.2),
    a.2.continuous_toFun.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))⟩,
    fun y => a.2.map_zero_left (u y), fun y => a.2.map_one_left (u y)⟩⟩

theorem framedEquiv_precomp (u : C(Y,X)) (g : C(X, @Framed R n)) :
    framedEquiv R n Y (g.comp u) = precompFraming u (framedEquiv R n X g) := rfl

/-- Lower only the regularity of the germ data. The commuting normal square
lets us retain the original homotopy as a map on I × X. -/
def forgetFraming (h : R.val ≤ S.val) (a : FramingData S n X) : FramingData R n X :=
  ⟨(Forget.realization (R := R) (S := S) h n).comp a.1,
   ⟨a.2.toContinuousMap,
    fun x => (a.2.map_zero_left x).trans
      (Forget.normal_square (R := R) (S := S) h (a.1 x)).symm,
    fun x => a.2.map_one_left x⟩⟩

theorem framedEquiv_forget_framed (h : R.val ≤ S.val) (g : C(X, @Framed S n)) :
    framedEquiv R n X ((Forget.framed (R := R) (S := S) h n).comp g) =
      forgetFraming (R := R) (S := S) h (framedEquiv S n X g) := rfl

theorem framedEquiv_forget {r s : ℕ∞} {hr : 1 ≤ r} {hs : 1 ≤ s}
    (h : r ≤ s) (g : C(X, Fiber s hs n)) :
    framedEquiv ⟨r,hr⟩ n X ((forget (hr := hr) (hs := hs) h n).comp g) =
      forgetFraming (R := ⟨r,hr⟩) (S := ⟨s,hs⟩) h (framedEquiv ⟨s,hs⟩ n X g) := rfl

theorem realizeFraming_forget (h : R.val ≤ S.val) (a : FramingData S n X) :
    realizeFraming (forgetFraming (R := R) (S := S) h a) =
      (Forget.framed (R := R) (S := S) h n).comp (realizeFraming a) := rfl

end RegularityProfile.Audit
