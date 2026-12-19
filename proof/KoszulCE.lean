import KoszulLeading

/-! Removing the leading action from the full CE formula. The
bracket term affects exterior words and does not touch the polynomial
symbols. Actions on the remaining coefficients can be arbitrary. -/
noncomputable section
namespace HaefligerThurston.Koszul
open TensorProduct ExteriorAlgebra MvPolynomial
variable {R L I W : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup W] [Module R W] [Fintype I] [DecidableEq I]

def left (I W : Type) [AddCommGroup W] [Module R W] (x : L) :
    Module.End R (Complex R L I W) :=
  TensorProduct.map (TensorProduct.map (LinearMap.mulLeft R (ι R x)) LinearMap.id) LinearMap.id

omit [Fintype I] [DecidableEq I] in
lemma left_apply (x : L) (v : E R L) (p : MvPolynomial I R) (w : W) :
    left I W x (entry v p w) = entry (ι R x * v) p w := by
  simp only [left,entry,map_tmul,LinearMap.mulLeft_apply,LinearMap.id_apply]

omit [Fintype I] [DecidableEq I] in
lemma left_preserves (x : L) {n : ℕ} {z : Complex R L I W}
    (hz : z ∈ degreeLT R L I W n) : left I W x z ∈ degreeLT R L I W n := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,l,w,hl,rfl⟩ := h
    exact Submodule.subset_span ⟨_,l,w,hl,left_apply ..⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

variable (C : Coordinates R L I)

lemma delta_cons (x : L) (v : E R L) (p : MvPolynomial I R) (w : W) :
    C.D W (entry (ι R x * v) p w) =
      (∑ i, entry v (C.u i x • (X i * p)) w) - left I W x (C.D W (entry v p w)) := by
  simp only [Coordinates.D,entry,map_tmul,Coordinates.d,LinearMap.sum_apply,
    Coordinates.delta,LinearMap.mulLeft_apply,LinearMap.id_apply,sum_tmul,map_sum]
  refine Eq.trans ?_ (Finset.sum_sub_distrib (s:=Finset.univ)
    (fun i => entry v (C.u i x • (X i * p)) w)
    (fun i => left I W x (entry (C.low i v) (X i * p) w)))
  apply Finset.sum_congr rfl
  intro i _
  simp only [Coordinates.low_cons,sub_tmul]
  change entry (C.u i x • v) (X i * p) w - entry (ι R x * C.low i v) (X i * p) w =
    entry v (C.u i x • (X i * p)) w - left I W x (entry (C.low i v) (X i * p) w)
  rw [left_apply,entry_smul_left,entry_smul_middle]

end HaefligerThurston.Koszul
