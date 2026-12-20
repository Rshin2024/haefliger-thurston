import Range.GLocal
import Range.BMask
import Range.BG

/-! Reverse transfer from a child chart to its parent chart.
Only child atoms in the image mask are retained, even when other
child regions overlap the parent carrier. -/
noncomputable section
namespace HTRange.R
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {p n r B k m : ℕ} {ρ : ℝ} {D : Geo.ArrowData p n r B}
  {W : Shape p B → Set (Set (E n))}
  {A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())}
  (L : Geo.Local D A ρ)

theorem revG_regions (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (s : Set (A.ι c.first)) :
    (L.P (c.sub e)).region ((A.refines (c.arrow e)).imageMask s) =
      (L.P (c.sub e)).region ((A.refines (c.arrow e)).imageMask Set.univ) ∩
        (L.P c).region s :=
  Partition.transfer_regions (L.P c) (L.P (c.sub e)) (A.refines (c.arrow e)).imageMask
    (L.nested c e) (A.refines (c.arrow e)).imageMask_iUnion s

theorem revG_sub (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) :
    (L.P (c.sub e)).region ((A.refines (c.arrow e)).imageMask Set.univ) ⊆ L.V c :=
  Partition.transfer_sub (L.P c) (L.P (c.sub e)) _ (revG_regions L c e)

/-- The entire parent face track lies inside the selected child region. -/
theorem revG_track (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) (t : Δ m) :
    Set.MapsTo ((L.F c).f (stdSimplex.map e t)) (D.K c.first)
      ((L.P (c.sub e)).region ((A.refines (c.arrow e)).imageMask Set.univ)) := by
  intro x hx
  rw [L.face c e t x hx]
  obtain ⟨i, hi⟩ := (A.P c.first).cover x hx
  obtain ⟨j, hj⟩ := (A.P (c.sub e).first).cover _ (D.maps (c.arrow e) hx)
  apply ((L.P (c.sub e)).mem_region _).mpr
  exact ⟨j, ⟨i, Set.mem_univ i, _, hj, x, hi, rfl⟩, L.into (c.sub e) j t hj⟩

variable (M : Marks)

def revG (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) :
    Model.Map (Z n r M (L.V (c.sub e))) (Z n r M (L.V c)) :=
  Partition.transfer r M (L.P c) (L.P (c.sub e)) (A.refines (c.arrow e)).imageMask
    (revG_regions L c e)

theorem revG_eq (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) :
    revG L M c e = (zIncl n r M (revG_sub L c e)).comp
      (zRestrict n r M ((L.P (c.sub e)).region_split
        ((A.refines (c.arrow e)).imageMask Set.univ))) := rfl

theorem revG_keep (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (s : Set (A.ι c.first)) (x : (Z n r M (L.V (c.sub e))).A) :
    ((L.P c).keep r M s).linear ((revG L M c e).linear x) =
      (revG L M c e).linear
        (((L.P (c.sub e)).keep r M ((A.refines (c.arrow e)).imageMask s)).linear x) :=
  Partition.keep_transfer r M (L.P c) (L.P (c.sub e)) _ (revG_regions L c e) s x

theorem revG_incl (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (x : (Z n r M (L.V (c.sub e))).A) :
    (zIncl n r M (Set.subset_univ (L.V c))).linear ((revG L M c e).linear x) =
      (zIncl n r M (Set.subset_univ (L.V (c.sub e)))).linear
        (((L.P (c.sub e)).keep r M ((A.refines (c.arrow e)).imageMask Set.univ)).linear x) :=
  Partition.incl_transfer r M (L.P c) (L.P (c.sub e)) _ (revG_regions L c e) x

end HTRange.R
