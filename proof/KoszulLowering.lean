import KoszulOrder

/-! A perturbation preserving the first-copy polynomial filtration is
allowed. On Koszul correction, its contribution decreases this filtration. -/
noncomputable section
namespace HaefligerThurston.Koszul
open TensorProduct MvPolynomial

variable {R L I W : Type} [CommRing R] [AddCommGroup L] [Module R L]
   [AddCommGroup W] [Module R W] [DecidableEq I] [Fintype I]

structure Perturbation (C : Coordinates R L I) (W : Type) [AddCommGroup W] [Module R W] where
  d : Module.End R (Complex R L I W)
  square : ∀ x, d (d x) = 0
  order : ∀ n, ∀ x ∈ degreeLT R L I W n, d x - C.D W x ∈ degreeLT R L I W n

namespace Perturbation
variable {C : Coordinates R L I} (P : Perturbation C W)

def T : Module.End R (Complex R L I W) := P.d * C.H W + C.H W * P.d

lemma residual {v : E R L} (hv : v ∈ C.core) (a b : List I) (w : W) :
    let x := entry (C.wedge a v) (symbol R b) w
    P.T x - ((a.length+b.length : ℕ):R) • x ∈ degreeLT R L I W b.length := by
  let x := entry (C.wedge a v) (symbol R b) w
  have hx : x ∈ degreeLT R L I W (b.length+1) :=
    Submodule.subset_span ⟨_,b,w,Nat.lt_succ_self _,rfl⟩
  have first := P.order _ _ (C.H_lowers hx)
  have second := C.H_lowers (P.order _ _ hx)
  rw [map_sub] at second
  have e : P.T x - ((a.length+b.length:ℕ):R) • x =
      (P.d (C.H W x) - C.D W (C.H W x)) +
      (C.H W (P.d x) - C.H W (C.D W x)) := by
    have f := C.basis_euler _ hv a b w
    change P.d (C.H W x) + C.H W (P.d x) - _ = _
    dsimp only at f ⊢
    unfold x
    rw [←f];abel
  change P.T x - _ ∈ _
  rw [e]
  exact Submodule.add_mem _ first second

lemma bottom_zero : ∀ z ∈ C.bottom W, P.T z = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,hv,w,rfl⟩ := h
    have e := P.residual hv [] [] w
    simp [degree_zero,Coordinates.wedge,symbol] at e
    exact (sub_eq_zero.mp e)
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
  | smul r _ _ h => rw [map_smul,h,smul_zero]

def reducible : Submodule R (Complex R L I W) := reachable (R:=R) (M:=Complex R L I W) P.T (C.bottom W) P.bottom_zero

lemma zero_reducible {v : E R L} (hv : v ∈ C.core) (w : W) :
    entry (I:=I) v 1 w ∈ P.reducible :=
  ⟨[],Submodule.subset_span ⟨v,hv,w,rfl⟩⟩

end Perturbation
end HaefligerThurston.Koszul
