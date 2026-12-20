import Family.MQGroupDefs
import Family.MManyGroup
import Family.GSmall
import Disproof.AManyLinear
import Disproof.AQCast

/-! A rational boundary between integral cycles becomes an integral
boundary after multiplication by one nonzero integer. -/
noncomputable section
namespace HTFamily.Many
open M groupHomology Critical.Component
open HTNegative.Many (qc qc_single qc_injective qc_clear q_independent)

variable {d : ℕ} {S : Subgroup (D d)}

private lemma dZ (u : ↥S × ↥S × ↥S) (a : ℤ) :
    (d₃₂ (coeffs S)).hom (Finsupp.single u a) =
      Finsupp.single (u.2.1, u.2.2) a - Finsupp.single (u.1 * u.2.1, u.2.2) a +
      Finsupp.single (u.1, u.2.1 * u.2.2) a - Finsupp.single (u.1, u.2.1) a :=
  d₃₂_single (A := coeffs S) u a

private lemma dQ (u : ↥S × ↥S × ↥S) (a : ℚ) :
    (d₃₂ (coeffsQ S)).hom (Finsupp.single u a) =
      Finsupp.single (u.2.1, u.2.2) a - Finsupp.single (u.1 * u.2.1, u.2.2) a +
      Finsupp.single (u.1, u.2.1 * u.2.2) a - Finsupp.single (u.1, u.2.1) a :=
  d₃₂_single (A := coeffsQ S) u a

theorem qc_d₃₂ (v : (↥S × ↥S × ↥S) →₀ ℤ) :
    qc ((d₃₂ (coeffs S)).hom v) = (d₃₂ (coeffsQ S)).hom (qc v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single u a =>
    rw [dZ (S := S) u a, qc_single u a, dQ (S := S) u (a : ℚ)]
    simp only [map_add, map_sub, qc_single]

theorem qc_pair (f g : S) :
    qc (pair f g) = pairQ f g := by
  simp only [pair, pairQ, map_sub, qc_single, Int.cast_one]

theorem clear_cycle (z : cycles₂ (coeffs S)) (q : cycles₂ (coeffsQ S))
    (hc : qc z.val = q.val) (hz : (H2π (coeffsQ S)).hom q = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ (H2π (coeffs S)).hom (m • z) = 0 := by
  obtain ⟨v, hv⟩ := (H2π_eq_zero_iff (A:=coeffsQ S) q).mp hz
  have hv' : (d₃₂ (coeffsQ S)).hom v = q.val := hv
  obtain ⟨m, hm, y, hy⟩ := qc_clear v
  refine ⟨m, hm, (H2π_eq_zero_iff (A:=coeffs S) (m • z)).mpr ⟨y, ?_⟩⟩
  change (d₃₂ (coeffs S)).hom y = m • z.val
  apply qc_injective
  rw [qc_d₃₂, hy, map_zsmul, hv', map_zsmul, hc]

theorem independent_torusClassQ (hs : S ≤ compactGroup d)
    (F G : Branch → S) (hc : ∀ b, F b * G b = G b * F b)
    (hi : Independent (fun b => (F b).val) (fun b => (G b).val)) :
    LinearIndependent ℚ (fun b => torusClassQ (F b) (G b) (hc b)) := by
  apply q_independent
  refine HTNegative.Many.independent (V := PlanarQ₂ S) (fun b => torusClassQ (F b) (G b) (hc b)) ?_
  intro l t ht a i hai hz
  let z : cycles₂ (coeffs S) := ∑ j, a j • pairChain (F (t j)) (G (t j)) (hc (t j))
  let q : cycles₂ (coeffsQ S) := ∑ j, a j • pairChainQ (F (t j)) (G (t j)) (hc (t j))
  have hq : (H2π (coeffsQ S)).hom q = 0 := by
    simp only [q, map_sum, map_zsmul]
    exact hz
  have he : qc z.val = q.val := by
    simp only [z, q, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
      map_zsmul, pairChain, pairChainQ, qc_pair]
  obtain ⟨m, hm, h⟩ := clear_cycle z q he hq
  have hsum : (∑ j, (m * a j) • torusClass (F (t j)) (G (t j)) (hc (t j))) = 0 := by
    simp only [z, map_zsmul, map_sum, Finset.smul_sum, smul_smul] at h
    exact h
  have integral := independent_torusClass hs F G hc hi
  rw [show (groupHomology (coeffs S) 2).isModule = AddCommGroup.toIntModule (PlanarH₂ S) from
    Subsingleton.elim _ _] at integral
  let _ : Module ℤ (PlanarH₂ S) := AddCommGroup.toIntModule _
  have hli := integral.comp t ht
  exact (mul_ne_zero hm hai)
    (linearIndependent_iff'.mp hli Finset.univ (fun j => m * a j) hsum i (Finset.mem_univ i))

/-- The cycles are independent in every intermediate subgroup containing the
compact isotopy component, represented by commuting pairs with disjoint moved sets. -/
theorem rational_tori [NeZero d] (h : IndependentFamily d) (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ε : ℝ) (F G : (ℕ → Bool) → S) (hc : ∀ b, F b * G b = G b * F b),
      0 < ε ∧ ε < δ ∧
      (∀ b, Critical.Small (d+1) 1 ε (F b).val ∧ Critical.Small (d+1) 1 ε (G b).val ∧
        ∀ x, (F b).val x = x ∨ (G b).val x = x) ∧
      LinearIndependent ℚ (fun b => torusClassQ (F b) (G b) (hc b)) := by
  let ε := min (δ/2) (1/2)
  have he : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have he' : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  obtain ⟨f, g, hf, hi⟩ := h ε he
  let F : (ℕ → Bool) → S := fun b => ⟨f b, h₀ (small_mem (Nat.succ_pos d) (hf b).1 he')⟩
  let G' : (ℕ → Bool) → S := fun b => ⟨g b, h₀ (small_mem (Nat.succ_pos d) (hf b).2.1 he')⟩
  have hc : ∀ b, F b * G' b = G' b * F b :=
    fun b => Subtype.ext (G.commuting (hf b).2.2)
  exact ⟨ε, F, G', hc, he, hlt, hf, independent_torusClassQ hs F G' hc hi⟩

end HTFamily.Many
