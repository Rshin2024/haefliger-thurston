import Ortho.Equiv
import Uniform.Sphere
import Uniform.Forget

/-!
# Boundary-preserving transfer and change of order

Two-sided homotopy inverses transfer exact boundary extension because
a homotopy on the sphere extends across a collar of the boundary.
-/

noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology unitInterval

def atOrder (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    ContinuousMap.HomotopyEquiv (Fiber r hr n) (BOFiber r hr n) :=
  @fiberEquiv ⟨r,hr⟩ n

theorem atOrder_basepoint (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    atOrder n r hr (@basepoint ⟨r,hr⟩ n) = @orthogonalPoint ⟨r,hr⟩ n :=
  @toOrthogonal_point ⟨r,hr⟩ n

theorem atOrder_invPoint (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (atOrder n r hr).symm (@orthogonalPoint ⟨r,hr⟩ n) = @basepoint ⟨r,hr⟩ n :=
  @toLinear_point ⟨r,hr⟩ n

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
  (e : ContinuousMap.HomotopyEquiv X Y)

theorem bounds_iff (f : C(Sphere k,X)) : Bounds (e.toFun.comp f) ↔ Bounds f := by
  refine ⟨fun h => ?_, fun h => h.post e.toFun⟩
  exact (h.post e.invFun).homotopic (e.left_inv.symm.comp (.refl f))

include e in
theorem extensions_iff :
    (∀ f : C(Sphere k,Y), Bounds f) ↔ (∀ f : C(Sphere k,X), Bounds f) :=
  ⟨fun h f => (bounds_iff e f).mp (h _), fun h f => (bounds_iff e.symm f).mp (h _)⟩

include e in
theorem fill_iff (N : ℕ) : Fill Y N ↔ Fill X N :=
  forall_congr' fun _ => imp_congr_right fun _ => extensions_iff e

theorem free_iff (f g : C(Sphere k,X)) :
    (e.toFun.comp f).Homotopic (e.toFun.comp g) ↔ f.Homotopic g := by
  refine ⟨fun h => ?_, fun h => (ContinuousMap.Homotopic.refl _).comp h⟩
  exact (e.left_inv.symm.comp (.refl f)).trans
    (((ContinuousMap.Homotopic.refl e.invFun).comp h).trans (e.left_inv.comp (.refl g)))

end

variable {n : ℕ} {r s t : ℕ∞} {hr : 1 ≤ r} {hs : 1 ≤ s} {ht : 1 ≤ t}

/-- Restrict the regularity certificate and retain the same path in BO. -/
def lower (h : r ≤ s) (n : ℕ) : C(BOFiber s hs n,BOFiber r hr n) where
  toFun z := ⟨(Forget.realization (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h n z.val.1,z.val.2),
    z.property.1.trans (congrArg (reduction n)
      (Forget.normal_square (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h z.val.1)).symm,z.property.2⟩
  continuous_toFun :=
    (((Forget.realization (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h n).continuous.comp
      continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _

theorem lower_path (h : r ≤ s) (z : BOFiber s hs n) :
    (lower (hr:=hr) h n z).val.2 = z.val.2 := rfl

theorem lower_square (h : r ≤ s) (z : Fiber s hs n) :
    lower (hr:=hr) h n (atOrder n s hs z) =
      atOrder n r hr (forget (hr:=hr) h n z) := rfl

theorem lower_refl (z : BOFiber r hr n) : lower (hr:=hr) le_rfl n z = z :=
  Subtype.ext (Prod.ext (Forget.realization_refl z.val.1) rfl)

theorem lower_comp (h : r ≤ s) (g : s ≤ t) (z : BOFiber t ht n) :
    lower (hr:=hr) h n (lower (hr:=hs) g n z) = lower (hr:=hr) (h.trans g) n z :=
  Subtype.ext (Prod.ext (Forget.realization_comp
    (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) (T:=⟨t,ht⟩) h g z.val.1) rfl)

end RegularityProfile.Ortho
