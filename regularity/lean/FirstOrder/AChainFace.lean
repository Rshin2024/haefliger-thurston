import FirstOrder.AChainDef

/-! A face condition suffices to transport the unnormalized differential.
There is no requirement that the retiming respect degeneracies. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k : ℕ} {I T : Type}

lemma pack_d_gen_succ (L : Place n I T) (x : Arr n (I × T) (k+1))
    (hf : ∀ j : Fin (k+2), packed L (pull j.succAbove x) = pull j.succAbove (packed L x)) :
    (X n I).d (pack L (Model.gen (M := X n (I × T)) (n := k+1) x)) =
      pack L ((X n (I × T)).d (Model.gen (M := X n (I × T)) (n := k+1) x)) := by
  rw [pack_gen L x, Model.d_succ (M := X n I) (n := k) (packed L x),
    Model.d_succ (M := X n (I × T)) (n := k) x, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, pack_gen_obj]
  exact congrArg (fun v : Arr n I k => (-1 : ℤ)^j.val • Model.gen (M := X n I) (n := k) v)
    (hf j).symm

lemma pack_d_of_faces (L : Place n I T)
    (hface : ∀ {k : ℕ} (x : Arr n (I × T) (k+1)), (∀ z, Fit (L.P z) (x.val z)) →
      ∀ j : Fin (k+2), packed L (pull j.succAbove x) = pull j.succAbove (packed L x))
    {z : (X n (I × T)).A} (hf : z ∈ Fits (n := n) L.P) :
    (X n I).d (pack L z) = pack L ((X n (I × T)).d z) := by
  refine fits_eq (f := (X n I).d.comp (pack L))
    (g := (pack L).comp (X n (I × T)).d) hf ?_
  rintro (_|k) x hx
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      Model.d_vertex (M := X n (I × T)) x, map_zero, pack_gen L x]
    exact Model.d_vertex (M := X n I) (packed L x)
  · exact pack_d_gen_succ L x (hface x hx)

end HTFirst.A
