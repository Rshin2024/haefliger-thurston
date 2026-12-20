import FirstOrder.AChainFace
import FirstOrder.AFitsExists
import FirstOrder.APacked

/-! Packing carries fitted chains to actual chains and preserves their boundaries. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k : ℕ} {I T : Type}

theorem pack_d (L : Place n I T) {z : (X n (I × T)).A}
    (hf : z ∈ Fits (n := n) L.P) :
    (X n I).d (pack L z) = pack L ((X n (I × T)).d z) :=
  pack_d_of_faces L (fun x hx => packed_face L x hx) hf

theorem pack_cycle (L : Place n I T) {z : (X n (I × T)).A}
    (hz : z ∈ (X n (I × T)).complex.cycles k)
    (hf : z ∈ Fits (n := n) L.P) :
    pack L z ∈ (X n I).complex.cycles k := by
  have hd : (X n (I × T)).d z = 0 := hz.2
  refine ⟨pack_grade L (k := k) hz.1, ?_⟩
  change (X n I).d (pack L z) = 0
  rw [pack_d L hf, hd, map_zero]

/-- The fit condition is imposed on the primitive itself. -/
theorem pack_boundary (L : Place n I T) {z : (X n (I × T)).A}
    (hz : z ∈ (X n (I × T)).grade (k+1))
    (hf : z ∈ Fits (n := n) L.P) :
    pack L ((X n (I × T)).d z) ∈ (X n I).complex.bounds k :=
  ⟨pack L z, pack_grade L hz, pack_d L hf⟩

end HTFirst.A
