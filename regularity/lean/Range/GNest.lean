import Range.GRegion

/-! # Carrier inclusion for each selected face word -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport HTRange.R

variable {p n r B : ℕ} {D : ArrowData p n r B} {W : Shape p B → Set (Set (E n))}
    {C : Coherent D p} {A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())}
    {ρ : ℝ} {k m : ℕ} {d : Bands C A}
    (H : ∀ k, ∀ c : SmallCell p B ρ k, Region d c)

private theorem same_region (c c' : SmallCell p B ρ k) (a : Arrow c.first c'.first)
    (he : c' = c) (ha : HEq a (Arrow.id c.first)) (i : A.ι c.first) :
    (H k c').partition.region ((A.refines a).imageMask {i}) ⊆ (H k c).part i := by
  subst c'
  obtain rfl := eq_of_heq ha
  intro y hy
  obtain ⟨j,hj,hyj⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨i',hi,hint⟩ := hj
  have eqi : i' = i := hi
  subst i'
  obtain ⟨x,hx,z,hz,hzx⟩ := hint
  have he : x = z := hzx.symm.trans (D.id _ _ (((A.P _).split _).sub hz))
  rw [he] at hx
  have eq : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp ((A.P _).pair hne) hx hz
  subst j
  exact hyj

theorem Region.nested (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (i : A.ι c.first) :
    (H m (c.sub e)).partition.region ((A.refines (c.arrow e)).imageMask {i}) ⊆
      (H k c).part i := by
  have hmk : m ≤ k := by simpa using Fintype.card_le_of_injective _ e.injective
  rcases hmk.eq_or_lt with he | hlt
  · subst m
    have hid : e = OrderEmbedding.id _ := DFunLike.ext _ _ (fun j =>
      congrFun e.strictMono.eq_id j)
    subst e
    exact same_region H c _ _ (Subtype.ext c.val.sub_id) c.val.arrow_id i
  intro y hy
  obtain ⟨j,hj,hyj⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨i',hi,hint⟩ := hj
  have eqi : i' = i := hi
  subst i'
  obtain ⟨x,hx,hclose⟩ := (H m (c.sub e)).outer j y hyj
  obtain ⟨z,hz,rfl⟩ := (A.refines (c.arrow e)).stable i j hint hx
  apply (H k c).inner i (stdSimplex.map e (stdSimplex.vertex 0)) z hz y
  rw [C.read_face c e _ z (((A.P _).split _).sub hz)]
  have hkp := c.property.2.1
  exact hclose.trans_le (d.mono (by omega))

end HTRange.Geo
