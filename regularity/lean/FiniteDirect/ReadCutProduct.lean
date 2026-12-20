import FiniteDirect.Order
import FiniteDirect.ReadCutBasic

/-!
# Reading a continuous map on a fat realization with parameters

Test an open subset of the product on each simplex. The parameter
factor is locally compact. The realization may be non-Hausdorff.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S)
open Filter
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [LocallyCompactSpace Y]

omit [FiniteDirect.Regularity] in
lemma open_quot_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Topology.IsQuotientMap f) {U : Set (B × Y)}
    (h : IsOpen {p : A × Y | (f p.1,p.2) ∈ U}) : IsOpen U :=
  isOpen_iff_continuous_mem.mpr
    (hf.continuous_lift_prod_left (g := fun q => q ∈ U) (isOpen_iff_continuous_mem.mp h))

omit [LocallyCompactSpace Y] [FiniteDirect.Regularity] in
lemma open_sigma_prod {A : ℕ → Type} [∀ k, TopologicalSpace (A k)]
    {U : Set ((Σ k, A k) × Y)}
    (h : ∀ k, IsOpen {p : A k × Y | (Sigma.mk k p.1,p.2) ∈ U}) : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨k,p⟩,y⟩ hy
  have hid : IsOpenMap (@id Y) := fun s hs => by simpa using hs
  have ho : IsOpenMap (Prod.map (Sigma.mk k : A k → Σ i, A i) (@id Y)) :=
    isOpenMap_sigmaMk.prodMap hid
  apply ho.nhds_le (p,y)
  exact (h k).mem_nhds hy

omit [FiniteDirect.Regularity] in
lemma open_prod_cells (D : Diagram) {U : Set (D.Space × Y)}
    (h : ∀ k, IsOpen {x : (S k × D.obj k) × Y | (D.cell x.1.1 x.1.2,x.2) ∈ U}) :
    IsOpen U :=
  open_quot_prod (isQuotientMap_quot_mk (r := D.Glue))
    (open_sigma_prod (A := fun k => S k × D.obj k) h)

omit [FiniteDirect.Regularity] in
lemma continuousAt_prod_cells {D : Diagram} {F : D.Space × Y → Z}
    {U : Set (D.Space × Y)} (ho : IsOpen U)
    (h : ∀ k (p : (S k × D.obj k) × Y), (D.cell p.1.1 p.1.2,p.2) ∈ U →
      ContinuousAt (fun x : (S k × D.obj k) × Y => F (D.cell x.1.1 x.1.2,x.2)) p)
    {z : D.Space × Y} (hz : z ∈ U) : ContinuousAt F z := by
  apply tendsto_nhds.mpr
  intro V hv hV
  have op : IsOpen (U ∩ F ⁻¹' V) := by
    apply open_prod_cells D
    intro k
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp,hp'⟩
    have hc := ((D.cell_continuous k).comp continuous_fst).prodMk (continuous_snd (Y:=Y))
    exact inter_mem ((ho.preimage hc).mem_nhds hp)
      ((h k p hp).preimage_mem_nhds (hv.mem_nhds hp'))
  exact mem_of_superset (op.mem_nhds ⟨hz,hV⟩) Set.inter_subset_right

end FiniteOrderTools.FiniteGerms.ReadCut
