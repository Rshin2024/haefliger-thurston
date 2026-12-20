import Family.MGroup

/-! A relation between actual group homology classes gives a controlled
certificate with no a priori bound assumed on any of the labels. -/
noncomputable section
namespace HTFamily.M
open groupHomology

variable {d : ℕ} {S : Subgroup (D d)}

theorem general_certificate (hs : S ≤ compactGroup d)
    (z : cycles₂ (coeffs S)) (hz : (H2π (coeffs S)).hom z = 0) :
    ∃ (j : ℕ) (w : Fin j → ℤ) (C : ℕ) (a b c : Fin j → D d),
      (∀ l, ctrl C (a l) ∧ ctrl C (b l) ∧ ctrl C (c l)) ∧
      Finsupp.mapDomain (raw S) z.val = ∑ l, w l • bd (a l) (b l) (c l) := by
  classical
  have hz' : z.val ∈ boundaries₂ (coeffs S) :=
    (H2π_eq_zero_iff (A:=coeffs S) z).mp hz
  obtain ⟨v,hv⟩ := hz'
  let Triples := ↥S × ↥S × ↥S
  have point (i : Triples) : ∃ C : ℕ, ctrl C i.1.val ∧ ctrl C i.2.1.val ∧ ctrl C i.2.2.val := by
    obtain ⟨A,hA⟩ := has_ctrl (hs i.1.property)
    obtain ⟨B,hB⟩ := has_ctrl (hs i.2.1.property)
    obtain ⟨D',hD⟩ := has_ctrl (hs i.2.2.property)
    obtain ⟨C,hC⟩ := exists_nat_ge (max A (max B D'))
    obtain ⟨u,v'⟩ := max_le_iff.mp hC
    obtain ⟨v'',w⟩ := max_le_iff.mp v'
    exact ⟨C,⟨hA.1.mono u u,hA.2.mono u u⟩,⟨hB.1.mono v'' v'',hB.2.mono v'' v''⟩,
      ⟨hD.1.mono w w,hD.2.mono w w⟩⟩
  choose c hc using point
  let f : Triples →₀ ℤ := v
  let t : Fin f.support.card → Triples := fun j => (f.support.equivFin.symm j).val
  refine ⟨f.support.card,fun j => f (t j),f.support.sup c,
    fun j => (t j).1.val,fun j => (t j).2.1.val,fun j => (t j).2.2.val,?_,?_⟩
  · intro j
    have hj : t j ∈ f.support := (f.support.equivFin.symm j).property
    have e : (c (t j) : ℝ) ≤ (f.support.sup c : ℕ) :=
      Nat.cast_le.mpr (Finset.le_sup hj)
    obtain ⟨a,b,u⟩ := hc (t j)
    exact ⟨⟨a.1.mono e e,a.2.mono e e⟩,⟨b.1.mono e e,b.2.mono e e⟩,
      ⟨u.1.mono e e,u.2.mono e e⟩⟩
  · have he : (d₃₂ (coeffs S)).hom f = z.val := hv
    rw [← he,project_bd,← Finset.sum_attach,Finset.attach_eq_univ,← f.support.equivFin.symm.sum_comp]

theorem sum_certificate (hs : S ≤ compactGroup d) {ι : Type} (F G : ι → S)
    (hc : ∀ i, F i * G i = G i * F i) (s : Finset ι) (k : ι → ℤ)
    (hz : (∑ i ∈ s, k i • torusClass (F i) (G i) (hc i)) = 0) :
    ∃ (j : ℕ) (w : Fin j → ℤ) (C : ℕ) (a b c : Fin j → D d),
      (∀ l, ctrl C (a l) ∧ ctrl C (b l) ∧ ctrl C (c l)) ∧
      (∑ i ∈ s, k i • torus (F i).val (G i).val) =
        ∑ l, w l • bd (a l) (b l) (c l) := by
  let z : cycles₂ (coeffs S) := ∑ i ∈ s, k i • pairChain (F i) (G i) (hc i)
  have h : (H2π (coeffs S)).hom z = 0 := by
    unfold z
    rw [map_sum]
    simp only [map_zsmul]
    exact hz
  obtain ⟨j,w,C,a,b,c,hu,he⟩ := general_certificate hs z h
  refine ⟨j,w,C,a,b,c,hu,?_⟩
  rw [← he]
  simp only [z, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_smul, pairChain, pair, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, raw, torus, edge]

end HTFamily.M
