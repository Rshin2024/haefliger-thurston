import KoszulDegree

/-! The Koszul homotopy lowers the ordinary polynomial order by one.
Every element of the algebraic tensor product has finite order. -/
noncomputable section
namespace HaefligerThurston.Koszul
open TensorProduct MvPolynomial

variable {R L I W : Type} [CommRing R] [AddCommGroup L] [Module R L]
   [AddCommGroup W] [Module R W]

lemma entry_add_left (v v' : E R L) (p : MvPolynomial I R) (w : W) :
    entry (v+v') p w = entry v p w + entry v' p w := by
  simp only [entry,add_tmul]

lemma entry_smul_left (r : R) (v : E R L) (p : MvPolynomial I R) (w : W) :
    entry (r • v) p w = r • entry v p w := by
  simp only [entry,smul_tmul']

lemma entry_smul_middle (r : R) (v : E R L) (p : MvPolynomial I R) (w : W) :
    entry v (r • p) w = r • entry v p w := by
  simp only [entry,tmul_smul,smul_tmul']

lemma exhaust (U : Submodule R (Complex R L I W))
    (h : ∀ n, degreeLT R L I W n ≤ U) (x : Complex R L I W) : x ∈ U := by
  induction x using TensorProduct.induction_on with
  | zero => exact U.zero_mem
  | add _ _ i j => exact U.add_mem i j
  | tmul y w =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add _ _ i j => rw [add_tmul]; exact U.add_mem i j
    | tmul v p =>
      have h1 (l : List I) : entry v (symbol R l) w ∈ U :=
        h (l.length+1) (Submodule.subset_span ⟨v,l,w,Nat.lt_succ_self _,rfl⟩)
      have h2 (a : MvPolynomial I R) (l : List I) : entry v (a * symbol R l) w ∈ U := by
        induction a using MvPolynomial.induction_on generalizing l with
        | C r =>
          have e : C r * symbol R l = r • symbol R l := (Algebra.smul_def r _).symm
          rw [e,entry_smul_middle]
          exact U.smul_mem r (h1 l)
        | add a b ha hb =>
          rw [add_mul,entry,tmul_add,add_tmul];exact U.add_mem (ha l) (hb l)
        | mul_X p i hp => rw [mul_assoc,←symbol_cons];exact hp _
      simpa only [entry,symbol,List.map_nil,List.prod_nil,mul_one] using h2 p []

namespace Coordinates
variable [DecidableEq I] [Fintype I] (C : Coordinates R L I)

lemma H_lowers {n : ℕ} {x : Complex R L I W}
    (hx : x ∈ degreeLT R L I W (n+1)) : C.H W x ∈ degreeLT R L I W n := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v,l,w,hl,rfl⟩ := hx
    rw [entry,H,map_tmul,LinearMap.id_apply,h,LinearMap.sum_apply,sum_tmul]
    apply Submodule.sum_mem _
    intro i _
    rw [insert,map_tmul]
    exact entry_mem _ w (polyLT_mono (Nat.le_of_lt_succ hl) (pderiv_symbol i l))
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

def bottom (W : Type) [AddCommGroup W] [Module R W] :=
  Submodule.span R {x : Complex R L I W | ∃ v ∈ C.core, ∃ w, x = entry v 1 w}

lemma basis_euler (v : E R L) (hv : v ∈ C.core) (l m : List I) (w : W) :
    let x := entry (C.wedge l v) (symbol R m) w
    C.D W (C.H W x) + C.H W (C.D W x) = ((l.length+m.length:ℕ):R) • x := by
  dsimp only
  rw [Nat.cast_smul_eq_nsmul]
  apply C.layer_formula
  exact Submodule.subset_span
    ⟨_, Submodule.subset_span ⟨l,m,v,C.core_low hv,rfl,rfl⟩,w,rfl⟩

end Coordinates
end HaefligerThurston.Koszul
