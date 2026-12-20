import FiniteDirect.Order
import FiniteDirect.FoldMesh
import FiniteDirect.StripHomology

/-!
# Fragment a finite-regularity transverse family along one coordinate

Every finite cycle becomes homologous to one whose individual simplices
are horizontal as germs on some interior wall. The wall may depend on the
simplex. All degeneracies are retained.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open FiniteOrderTools Strip Filter Set Fold

variable {n p : ℕ} {R : Region n}

namespace Fold

omit [FiniteDirect.Regularity] in
lemma send_eq {X : Obj} (H : Movie X X) (b : Bool) (z : X.Ch p) :
    H.send b p z = Finsupp.mapDomain (H.endpoint b) z := by
  apply Obj.on_support (H.send b p) (Finsupp.lmapDomain ℤ ℤ (H.endpoint b)) z
  intro x _
  rw [Movie.send_gen,Finsupp.lmapDomain_apply,Obj.gen,Obj.gen,Finsupp.mapDomain_single]

omit [FiniteDirect.Regularity] in
lemma send_mem {X : Obj} (H : Movie X X) (b : Bool) (z : X.Ch p)
    (x : X.simplex p) (hx : x ∈ (H.send b p z).support) :
    ∃ u ∈ z.support, H.endpoint b u = x := by
  classical
  rw [send_eq] at hx
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hx)

end Fold

theorem fragment (hK : IsCompact R.K) (hB : R.B ⊆ R.K)
    (r : Fin n) {lo hi : ℝ} (h : lo < hi)
    (z : (obj R).Ch (p+1)) (hz : (obj R).d p z = 0) :
    ∃ w : (obj R).Ch (p+2), ∀ u ∈ (z + (obj R).d (p+1) w).support,
      ∃ t ∈ Ioo lo hi, Blank u r t := by
  let N := 2*(p+1+1)+1
  obtain ⟨W⟩ := Walls.exists_walls N r h
  obtain ⟨ε,S,hs⟩ := exists_movie W hK hB z.support
  let H := movie W S R
  obtain ⟨u,hu⟩ := H.cycle z hs hz
  have e : H.send false (p+1) z = z := by
    apply Obj.on_support (H.send false (p+1)) LinearMap.id z
    intro x _
    rw [Movie.send_gen,LinearMap.id_apply]
    exact congrArg (obj R).gen (movie_start W S x)
  let y := H.send true (p+1) z
  have hy : y = z + (obj R).d (p+1) u := by
    rw [hu,e,add_sub_cancel]
  have cy : (obj R).d p y = 0 := by rw [hy,map_add,hz,Obj.d_sq,add_zero]
  let P : Germ R (p+1) → Prop := fun a => ∃ t ∈ Ioo lo hi, Blank a r t
  obtain ⟨δ,hδ,hd⟩ := S.small_mesh (k := p+1) (Nat.lt_succ_self _)
  have small : ∀ x ∈ y.support, ∀ v : V (p+1) → AffinePlot.Point (p+1),
      (∀ i j, dist (v i).val (v j).val < δ) → P ((affine R).read v x) := by
    intro x hx v hv
    obtain ⟨b,hb,rfl⟩ := send_mem H true z x hx
    obtain ⟨a,ha⟩ := hd v hv
    exact ⟨W.level a,W.bounds a,blank_of_flat W S (hs _ hb) ha⟩
  obtain ⟨v,hv⟩ := (affine R).subdivide y cy P hδ small
  refine ⟨u+v,?_⟩
  rw [map_add,← add_assoc,← hy]
  exact hv

end FiniteTransport.Box
