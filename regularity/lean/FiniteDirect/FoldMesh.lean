import FiniteDirect.Order
import FiniteDirect.FoldMovie
import FiniteDirect.StripMesh

/-! One uniform mesh makes each deformed subsimplex horizontal on at
least one of the prescribed interior walls. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter Set FiniteOrderTools Strip
open AffinePlot (Point bary)
open scoped Topology ContDiff

variable {N k m n : ℕ} {r : Fin n} {lo hi ε : ℝ} {R : Region n}

namespace Stair
variable (S : Stair N ε)

omit [FiniteDirect.Regularity] in
theorem small_mesh (hN : 2*(k+1) < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m} (v : V m → Point k),
      (∀ i j, dist (v i).val (v j).val < δ) →
      ∃ a, ∀ s t : Δ m, S.twist a (bary v s) = S.twist a (bary v t) := by
  choose a ha using fun t : Δ k => S.locally_constant t hN
  let U (t : Δ k) := interior {z | S.twist (a t) z = S.twist (a t) t}
  have cover : univ ⊆ ⋃ t, U t := fun t _ =>
    mem_iUnion.mpr ⟨t,mem_interior_iff_mem_nhds.mpr (ha t)⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t => (show IsOpen (U t) from isOpen_interior)) cover
  refine ⟨δ/2,half_pos hδ,fun {m} v hv => ?_⟩
  obtain ⟨b,hb⟩ := hd (v 0) (mem_univ _)
  have h (s : Δ m) : S.twist (a b) (bary v s) = S.twist (a b) b := by
    apply interior_subset (s := {z | S.twist (a b) z = S.twist (a b) b})
    apply hb
    change dist (bary v s).val (v 0).val < δ
    rw [dist_comm]
    exact (AffinePlot.Stairs.bary_near (v 0) s (fun j => (hv 0 j).le)).trans_lt (half_lt_self hδ)
  exact ⟨a b, fun s t => (h s).trans (h t).symm⟩

end Stair

variable (W : Walls N r lo hi) (S : Stair N ε)

lemma blank_of_flat {u : Germ R k} (h : Live W S u) {v : V m → Point k}
    {a : Fin N} (he : ∀ s t : Δ m, S.twist a (bary v s) = S.twist a (bary v t)) :
    Blank ((affine R).read v ((movie W S R).endpoint true u)) r (W.level a) := by
  have ht := (tracks_affine v (run W S u (constant k true))).comp
    (run_tracks W S h _) (affineSpot_cont v) (fun _ e => e)
  refine ht.horizontal_on ?_ (fun _ => rfl)
  intro p hp
  have hf := W.full a p.2 hp
  have hi := bend_full W S a p.2 hf.self_of_nhds (bary v p.1)
  filter_upwards [(continuous_snd.tendsto p).eventually hf] with z hz
  change (prism W S (constant k true)).map (affineSpot v z) =
    (prism W S (constant k true)).map (affineSpot v p)
  rw [prism_true,prism_true]
  exact (bend_full W S a z.2 hz _).trans ((he z.1 p.1).trans hi.symm)

end FiniteTransport.Box.Fold
