import Uniform.ForgetWitness

/-!
# Forgetting differentiability on the derivative path fibers

The map sends each germ to the same germ with weaker differentiability
certificates. It retains all simplex weights and the full path of frames.
This construction includes the smooth endpoint.
-/
noncomputable section
namespace RegularityProfile
open scoped Topology ContDiff

/-- View an order-s framed germ at order r along a comparison r ≤ s. -/
def forget {r s : ℕ∞} {hr : 1 ≤ r} {hs : 1 ≤ s}
    (h : r ≤ s) (n : ℕ) : C(Fiber s hs n,Fiber r hr n) :=
  Forget.framed (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h n

variable {r s t : ℕ∞} {hr : 1 ≤ r} {hs : 1 ≤ s} {ht : 1 ≤ t}
    (h : r ≤ s) (g : s ≤ t) (n : ℕ)

theorem forget_projection (x : Fiber s hs n) :
    (forget (hr:=hr) h n x).val.1 =
      Forget.realization (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h n x.val.1 := rfl

@[simp] theorem forget_path (x : Fiber s hs n) :
    (forget (hr:=hr) h n x).val.2 = x.val.2 := rfl

@[simp] theorem forget_basepoint :
    forget (hr:=hr) (hs:=hs) h n (@basepoint ⟨s,hs⟩ n) = @basepoint ⟨r,hr⟩ n :=
  Forget.framed_basepoint (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h n

@[simp] theorem forget_refl_apply (x : Fiber r hr n) :
    forget (hr:=hr) (hs:=hr) le_rfl n x = x :=
  Forget.framed_refl x

@[simp] theorem forget_refl :
    forget (hr:=hr) (hs:=hr) le_rfl n = ContinuousMap.id (Fiber r hr n) :=
  ContinuousMap.ext (forget_refl_apply n)

@[simp] theorem forget_comp_apply (x : Fiber t ht n) :
    forget (hr:=hr) (hs:=hs) h n (forget (hr:=hs) g n x) =
      forget (hr:=hr) (hs:=ht) (h.trans g) n x :=
  Forget.framed_comp (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) (T:=⟨t,ht⟩) h g x

@[simp] theorem forget_comp :
    (forget (hr:=hr) (hs:=hs) h n).comp (forget (hr:=hs) (hs:=ht) g n) =
      forget (hr:=hr) (hs:=ht) (h.trans g) n :=
  ContinuousMap.ext (forget_comp_apply (hr:=hr) (hs:=hs) (ht:=ht) h g n)

/-- The two endpoint values differ even as points of the path fiber.
The witnesses use the identity edge and its endpoint in the fat nerve. -/
theorem forget_nonconstant :
    ∃ x y : Fiber s hs n, forget (hr:=hr) h n x ≠ forget (hr:=hr) h n y := by
  refine ⟨Forget.midpoint ⟨s,hs⟩ n,@basepoint ⟨s,hs⟩ n,?_⟩
  rw [forget_basepoint]
  exact Forget.midpoint_ne (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) h n

end RegularityProfile
