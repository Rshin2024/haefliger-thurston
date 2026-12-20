import Disproof.GSubdivision
import FiniteDirect.Fold
import FiniteDirect.StripPrism
import FiniteDirect.StripSupport

/-! # Support and boundary identities for a finite straightening -/

namespace HTRange.C
open FiniteOrderTools Strip Finsupp HTNegative.Reverse
open FiniteTransport.Box.Fold (send_mem)

variable {A : Obj} {k j p : ℕ}

theorem divide_mem (D : Affine A) (z : A.Ch k) (l : ℕ)
    (P : A.simplex k → Prop)
    (h : ∀ x ∈ z.support, ∀ v : V k → AffinePlot.Point k, P (D.read v x)) :
    ∀ y ∈ (D.divide k l z).support, P y := by
  let U := supported ℤ ℤ {x | P x}
  have he : D.divide k l z ∈ U := by
    rw [Obj.expand z, map_sum]
    apply U.sum_mem
    intro x hx
    rw [map_zsmul, D.divide_gen, Affine.draw]
    apply U.smul_mem
    apply render_supported
    intro v
    exact single_mem_supported ℤ 1 (h x hx v)
  exact fun _ hy => he hy

theorem prism_mem (H : Movie A A) (z : A.Ch k) (P : A.simplex (k+1) → Prop)
    (h : ∀ x ∈ z.support, ∀ v : V (k+1) → V k × Bool, P (H.run x v)) :
    ∀ y ∈ (H.prism k z).support, P y := by
  let U := supported ℤ ℤ {x | P x}
  have he : H.prism k z ∈ U := by
    rw [Obj.expand z, map_sum]
    apply U.sum_mem
    intro x hx
    rw [map_zsmul, Movie.prism_gen, Movie.evaluate]
    apply U.smul_mem
    apply render_supported
    intro v
    exact single_mem_supported ℤ 1 (h x hx v)
  exact fun _ hy => he hy

theorem send_start (H : Movie A A) (z : A.Ch k)
    (h : ∀ x ∈ z.support, H.endpoint false x = x) :
    H.send false k z = z := by
  apply Obj.on_support (H.send false k) LinearMap.id z
  intro x hx
  rw [Movie.send_gen, LinearMap.id_apply, h x hx]

/-- First subdivide a cycle and then straighten it, remembering one boundary
for the composite change. -/
theorem straighten_cycle (D : Affine A) (H : Movie A A) (z : A.Ch (k+1))
    (hz : A.d k z = 0) (l : ℕ) (h : ∀ x ∈ (D.divide (k+1) l z).support, H.ok x)
    (hs : ∀ x : A.simplex (k+1), H.ok x → H.endpoint false x = x) :
    ∃ w : A.Ch (k+2), A.d (k+1) w = H.send true (k+1) (D.divide (k+1) l z) - z := by
  have hd : A.d k (D.divide (k+1) l z) = 0 := by rw [D.divide_d, hz, map_zero]
  obtain ⟨v, hv⟩ := H.cycle _ h hd
  have ht := D.track_d z l
  rw [hz, map_zero, add_zero] at ht
  rw [send_start H _ (fun x hx => hs x (h x hx))] at hv
  exact ⟨v + D.track (k+1) l z, by rw [map_add, hv, ht, sub_add_sub_cancel]⟩

/-- A prism supported on joint plots corrects the boundary of a straightened
filling. The subdivision track corrects its remaining change of mesh. -/
theorem relative (D : Affine A) (H : Movie A A) (P T : Part A)
    (read : ∀ {i j} {x : A.simplex j}, P.mem x →
      ∀ v : V i → AffinePlot.Point j, P.mem (D.read v x))
    (ok : ∀ {j} (x : A.simplex j), T.mem x → H.ok x)
    (start : ∀ {j} (x : A.simplex j), T.mem x → H.endpoint false x = x)
    (finish : ∀ {j} (x : A.simplex j), T.mem x → P.mem (H.endpoint true x))
    (side : ∀ {i j} (x : A.simplex j), T.mem x → P.mem x →
      ∀ v : V i → V j × Bool, P.mem (H.run x v))
    (mesh : ∀ {j} (z : A.Ch j), ∃ l, T.Support (D.divide j l z))
    (h : Acyclic A p) : P.AcyclicOn p := by
  intro j hj z hz hd
  obtain ⟨w, hw⟩ := h j hj z hd
  obtain ⟨l, hl⟩ := mesh w
  let u := D.divide (j+2) l w
  let b := A.d (j+1) u
  have hb : b = D.divide (j+1) l z := by
    unfold b u
    rw [D.divide_d, hw]
  have hbP : P.Support b := by
    rw [hb]
    exact divide_mem D z l P.mem (fun x hx => read (hz x hx))
  have hbT : T.Support b := hl.d
  have hend : P.Support (H.send true (j+2) u) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := send_mem H true u x hx
    exact finish a (hl a ha)
  have hside : P.Support (H.prism (j+1) b) :=
    prism_mem H b P.mem (fun x hx => side x (hbT x hx) (hbP x hx))
  have ht : P.Support (D.track (j+1) l z) :=
    fun _ hx => track_supported D P.mem read z hz l hx
  refine ⟨_, (hend.sub hside).sub ht, ?_⟩
  have hpr := H.boundary u (fun x hx => ok x (hl x hx))
  rw [send_start H u (fun x hx => start x (hl x hx))] at hpr
  have e : H.send true (j+2) u - H.prism (j+1) b =
      A.d (j+2) (H.prism (j+2) u) + u := by
    apply sub_eq_iff_eq_add.mpr
    unfold b
    rw [add_right_comm, hpr, sub_add_cancel]
  have htr := D.track_d z l
  rw [hd, map_zero, add_zero] at htr
  rw [e, map_sub, map_add, A.d_sq, zero_add, htr]
  change b - _ = z
  rw [hb, sub_sub_cancel]

end HTRange.C
