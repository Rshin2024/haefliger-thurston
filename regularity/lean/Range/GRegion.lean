import Range.GBands

/-! # Choosing open pieces around the chart tracks of each small cell -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport HTRange.R

variable {p n r B : ℕ} {D : ArrowData p n r B} {W : Shape p B → Set (Set (E n))}
    {C : Coherent D p} {A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())}
    {ρ : ℝ} {k : ℕ}

/-- Each atom's entire track has a buffer to spare. The outer estimate
uses the initial parameter only. -/
structure Region (d : Bands C A) (c : SmallCell p B ρ k) where
  part : A.ι c.first → Set (E n)
  balls : ∀ i, BallUnion r (part i)
  sep : Pairwise (fun i j => Disjoint (part i) (part j))
  inner : ∀ i t x, x ∈ (A.P c.first).part i → ∀ y,
    dist y ((C.read c).f t x) < d.a (p-k+1) → y ∈ part i
  outer : ∀ i y, y ∈ part i → ∃ x ∈ (A.P c.first).part i,
    dist y ((C.read c).f (stdSimplex.vertex 0) x) < d.a (p-k)

variable {d : Bands C A} {c : SmallCell p B ρ k}

namespace Region

theorem choose (d : Bands C A) (c : SmallCell p B ρ k)
    (move : ∀ s t : Δ k, ∀ x ∈ D.K c.first,
      dist ((C.read c).f s x) ((C.read c).f t x) < d.a (p-k+1)) :
    Nonempty (Region d c) := by
  obtain ⟨V,hb,sep,inner,outer⟩ :=
    d.fit (p-k) _ c.property.1 c.val.γ (c.val.param (stdSimplex.vertex 0))
  refine ⟨⟨V,hb,sep,?_,outer⟩⟩
  intro i t x hx y hy
  apply inner i x hx y
  change dist y ((C.read c).f (stdSimplex.vertex 0) x) < _
  refine (dist_triangle _ ((C.read c).f t x) _).trans_lt ?_
  linarith [move t (stdSimplex.vertex 0) x (((A.P c.first).split i).sub hx), d.pos (p-k+1)]

variable (H : Region d c)

theorem into (i : A.ι c.first) (t : Δ k) :
    Set.MapsTo ((C.read c).f t) ((A.P c.first).part i) (H.part i) := by
  intro x hx
  exact H.inner i t x hx _ (by rw [dist_self]; exact d.pos _)

def total := ⋃ i, H.part i

theorem opened (i) : IsOpen (H.part i) := by
  obtain ⟨ι,_,U,hu,_,he⟩ := H.balls i
  rw [he]
  exact isOpen_iUnion fun j => (hu j).1

theorem open_total : IsOpen H.total := isOpen_iUnion H.opened

theorem piece_split (i) : Split H.total (H.part i) := by
  refine ⟨Set.subset_iUnion _ i, ?_, (H.opened i).preimage continuous_subtype_val⟩
  rw [← isOpen_compl_iff]
  have e : (Subtype.val ⁻¹' H.part i : Set H.total)ᶜ =
      Subtype.val ⁻¹' (⋃ j ∈ ({i} : Set (A.ι c.first))ᶜ, H.part j) := by
    ext x
    simp only [Set.mem_compl_iff,Set.mem_preimage,Set.mem_iUnion,Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp x.property
      exact ⟨j,fun he => h (he ▸ hj),hj⟩
    · rintro ⟨j,hj,hx⟩ he
      exact Set.disjoint_left.mp (H.sep hj) hx he
  rw [e]
  exact (isOpen_iUnion (fun j => isOpen_iUnion (fun _ => H.opened j))).preimage
    continuous_subtype_val

def partition : Partition H.total (A.ι c.first) where
  part := H.part
  split := H.piece_split
  pair := H.sep
  cover _ h := Set.mem_iUnion.mp h

end Region

end HTRange.Geo
