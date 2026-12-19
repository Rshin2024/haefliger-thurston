import WeightedCENilpotent

/-!
# Comparison between the image model and the truncated CE complex

The exterior algebra of the truncated Lie algebra embeds in the
ambient exterior algebra. Its degree-k image is exactly the image
of the cutoff on positive degree-k chains. The two differentials
and each projection commute under these identifications.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M} {k : ℕ}
  {a b N U : ℤ} {ha : 0 ≤ a} {hb : 0 ≤ b}

theorem W_map (f : L →ₗ[ℚ] M) (I : Submodule ℚ L) (k : ℕ) :
    W (I.map f) k = (W I k).map (ExteriorAlgebra.map f).toLinearMap := by
  apply le_antisymm
  · intro z hz
    induction hz using W_induction with
    | scalar r =>
      exact Submodule.mem_map.mpr ⟨_,scalar_mem r,AlgHom.commutes _ r⟩
    | add _ _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | cons _ _ _ hx _ ih =>
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨u,hu,rfl⟩ := ih
      exact Submodule.mem_map.mpr ⟨_,cons_mem hx hu,by
        rw [AlgHom.toLinearMap_apply,map_mul,map_apply_ι]; rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact map_mem f (fun x hx => Submodule.mem_map.mpr ⟨x,hx,rfl⟩) hz

namespace Grading

theorem band_eq (G : Grading L) (a N : ℤ) (k : ℕ) : G.band a N k = W (G.carrier a N) k := by
  rw [carrier,W_map,band,pos_equals]
  rfl

namespace Slice

def embed : E (G.Slice a N ha) →ₐ[ℚ] E L := ExteriorAlgebra.map incl

lemma embed_injective : Function.Injective (embed : E (G.Slice a N ha) →ₐ[ℚ] E L) :=
  ExteriorAlgebra.map_injective_field (LinearMap.ker_eq_bot.mpr incl_injective)

lemma embed_single (x : G.Slice a N ha) : embed (ι ℚ x) = ι ℚ (incl x) :=
  map_apply_ι _ _

lemma embed_mem {z : E (G.Slice a N ha)} (hz : z ∈ W ⊤ k) :
    embed z ∈ G.band a N k := by
  rw [band_eq]
  exact map_mem _ (fun x _ => incl_mem x) hz

theorem image_eq (G : Grading L) (N : ℤ) (ha : 0 ≤ a) (k : ℕ) :
    (W ⊤ k).map (embed (G := G) (N := N) (ha := ha)).toLinearMap = G.band a N k := by
  have h : (⊤ : Submodule ℚ (G.Slice a N ha)).map incl = G.carrier a N := by
    apply le_antisymm
    · rintro _ ⟨x,_,rfl⟩; exact incl_mem x
    · intro x hx; exact Submodule.mem_map.mpr ⟨⟨x,hx⟩,Submodule.mem_top,rfl⟩
  rw [band_eq,← h,W_map]
  rfl

lemma embed_fixed (z : E (G.Slice a N ha)) : G.cut N (embed z) = embed z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp [cut]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | ι_mul u x ih => rw [map_mul,embed_single,cut_mul,cut_single,fixed,ih]

lemma embed_act (x : G.Slice a N ha) (z : E (G.Slice a N ha)) :
    embed (act x z) = G.cut N (act (incl x) (embed z)) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | ι_mul u y ih =>
    rw [act_cons,map_add,map_mul,map_mul,embed_single,embed_single,incl_lie,ih,
        map_mul,embed_single,act_cons,map_add,cut_mul,cut_mul,cut_single,cut_single,fixed,embed_fixed]

theorem embed_d (z : E (G.Slice a N ha)) : embed (d z) = G.bd N (embed z) := by
  unfold bd
  rw [LinearMap.comp_apply]
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | ι_mul u x ih =>
    rw [d_cons,map_sub,map_mul,embed_single,ih,embed_act,map_mul,embed_single,d_cons,
      map_sub,cut_mul,cut_single,fixed]

end Slice

namespace GradedMap
variable (F : GradedMap G D)

lemma project_chain (hba : b ≤ a) (hUN : U ≤ N) (z : E (G.Slice a N ha)) :
    Slice.embed (ExteriorAlgebra.map (F.projection (hb := hb) hba hUN).toLinearMap z) =
    D.cut U (F.chain (Slice.embed z)) := by
  unfold chain
  simp only [AlgHom.toLinearMap_apply]
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp [cut]
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | ι_mul u x ih =>
    rw [map_mul,map_apply_ι,map_mul,Slice.embed_single,ih,map_mul,Slice.embed_single,map_mul,
      map_apply_ι,cut_mul,cut_single]
    rfl

end GradedMap
end Grading

/-- Vanishing of the induced map on CE homology, stated on representatives. -/
def Kills (f : L →ₗ⁅ℚ⁆ M) (k : ℕ) : Prop :=
  ∀ z ∈ W (⊤ : Submodule ℚ L) k, d z = 0 →
    ∃ y ∈ W (⊤ : Submodule ℚ M) (k+1), d y = ExteriorAlgebra.map f.toLinearMap z

namespace Grading.GradedMap
variable (F : GradedMap G D)

theorem projection_iff (hba : b ≤ a) (hUN : U ≤ N) (k : ℕ) :
    Kills (F.projection (ha := ha) (hb := hb) hba hUN) k ↔
    ∀ z ∈ G.band a N k, G.bd N z = 0 →
      ∃ y ∈ D.band b U (k+1), D.bd U y = D.cut U (F.chain z) := by
  constructor
  · intro kill z hz cyc
    rw [← Slice.image_eq G N ha] at hz
    obtain ⟨v,hv,e⟩ := hz
    change Slice.embed v = z at e
    subst z
    have c : d v = 0 := by
      apply Slice.embed_injective
      rw [Slice.embed_d,cyc,map_zero]
    obtain ⟨w,hw,eq⟩ := kill v hv c
    exact ⟨_,Slice.embed_mem hw,by rw [← Slice.embed_d,eq,F.project_chain]⟩
  · intro kill z hz cyc
    have c : G.bd N (Slice.embed z) = 0 := by rw [← Slice.embed_d,cyc,map_zero]
    obtain ⟨y,hy,eq⟩ := kill _ (Slice.embed_mem hz) c
    rw [← Slice.image_eq D U hb] at hy
    obtain ⟨v,hv,e⟩ := hy
    change Slice.embed v = y at e
    subst y
    refine ⟨v,hv,Slice.embed_injective ?_⟩
    rw [Slice.embed_d,eq,F.project_chain]

end Grading.GradedMap

end
end HaefligerThurston.WeightedCE
