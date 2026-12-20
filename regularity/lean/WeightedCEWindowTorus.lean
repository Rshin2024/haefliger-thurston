import WeightedCEWindowRepair

/-!
# Uniform fixed-width contractions and the torus CE comparison

Combining the degree-p loss with the loss of the finitely many covering
operators in degree p+1 gives one constant independent of the precision.
The same ambient linear homotopy works for every upper cutoff pair
satisfying the additive bound.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading Balls

variable {X ι L : Type} [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℚ L] {δ : ℝ} {n p : ℕ} {G : Grading L}
  {A : Atlas X ι L δ n} {a b c : ℤ} {H : E L →ₗ[ℚ] E L}

namespace WeightedAtlas

def joined (A : Atlas X ι L δ n) (H : E L →ₗ[ℚ] E L)
    (J : Finset ι → E L →ₗ[ℚ] E L) :=
  ∑ K, J K ∘ₗ repair H ∘ₗ A.part.piece K

variable {J : Finset ι → E L →ₗ[ℚ] E L}

lemma joined_localized (h : A.Localized p H) (hJ : ∀ K, Fills A p K (J K)) :
    A.Localized (p+1) (overwrite (p+1) H (joined A H J)) := by
  refine h.extend ?_
  intro S z hz
  have each (K : Finset ι) :
      d (J K (repair H (A.part.piece K z))) = repair H (A.part.piece K z) ∧
      J K (repair H (A.part.piece K z)) ∈ W (A.V (grow S (radius δ (p+1)))) (p+2) := by
    obtain ⟨m,lim⟩ := A.piece_control K hz
    by_cases e : A.part.piece K z = 0
    · simp [e]
    obtain ⟨size,act⟩ := lim e
    obtain ⟨cy,supp⟩ := h.cycle m
    obtain ⟨eq,mem⟩ := hJ K size _ supp cy
    exact ⟨eq,mem S act⟩
  rw [joined,LinearMap.sum_apply,map_sum]
  constructor
  · simp only [LinearMap.comp_apply,fun K => (each K).1]
    rw [← map_sum,A.part.piece_sum,repair_apply,sub_add_cancel]
  · exact Submodule.sum_mem _ (fun K _ => (each K).2)

lemma joined_window (part : ∀ i, G.Graded (A.part.θ i))
    (hp : p+1 ≤ n) (ha : 0 ≤ a) (hab : b ≤ a) (hbc : c ≤ b)
    (h : Window G a b p H) (hJ : ∀ K, Window G b c n (J K)) :
    Window G a c (p+1) (overwrite (p+1) H (joined A H J)) := by
  refine (h.target hbc).extend ?_ ?_
  · intro z hz
    rw [joined,LinearMap.sum_apply]
    exact Submodule.sum_mem _ (fun K _ => (hJ K).maps _ hp _
      (h.repair_maps ha hab (Partition.piece_lower part K hz)))
  · intro z hz w
    rw [joined,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro K _
    simp only [LinearMap.comp_apply,Partition.piece_cut part K hz]
    exact h.next_desc ha hab (hJ K) hp (Partition.piece_lower part K hz) w

variable (T : WeightedAtlas A G)
include T

theorem uniform_degree (p : ℕ) (hp : p ≤ n) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H, A.Localized p H ∧ Window G (C*b) b p H := by
  induction p with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro b hb
    refine ⟨0,?_,Window.zero⟩
    intro k hk hk'
    omega
  | succ p ih =>
    obtain ⟨C,hC,prev⟩ := ih (by omega)
    obtain ⟨D,hD,next⟩ := T.uniform hp
    refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
    intro b hb
    have d := one_le_mul_of_one_le_of_one_le hD hb
    obtain ⟨H,hH,wH⟩ := prev (D*b) d
    obtain ⟨J,hJ⟩ := next b hb
    rw [mul_assoc]
    have e := le_mul_of_one_le_left (by omega : 0 ≤ D*b) hC
    exact ⟨_,joined_localized hH (fun K => (hJ K).1),
      joined_window T.part hp (by omega) e (le_mul_of_one_le_left (by omega) hD)
        wH (fun K => (hJ K).2)⟩

theorem torus_window :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H,
      ContractsOn ⊤ ⊤ n H ∧ Window G (C*b) b n H := by
  obtain ⟨C,hC,f⟩ := T.uniform_degree n le_rfl
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨H,hH,wH⟩ := f b hb
  exact ⟨H,hH.global,wH⟩

/-- A uniform comparison on all positive truncations. It produces one
homotopy for each lower target scale b, independent of N and U. -/
theorem torus_additive :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H : E L →ₗ[ℚ] E L,
      ∀ a N U : ℤ, C*b ≤ a → U+(C-1)*b ≤ N →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z ∈ G.band a N k,
        G.cut U (H z) ∈ G.band b U (k+1) ∧
        G.bd U (G.cut U (H z)) + G.cut U (H (G.bd N z)) = G.cut U z := by
  obtain ⟨C,hC,f⟩ := T.torus_window
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨H,hH,wH⟩ := f b hb
  refine ⟨H,?_⟩
  intro a N U ha hN k hk hkn z hz
  have m := pos_mono ha (band_pos hz)
  have y := lower_pos (wH.maps k hkn _ (pos_lower m))
  refine ⟨Submodule.mem_map.mpr ⟨_,y,rfl⟩,?_⟩
  have e := (hH k hk hkn z (pos_degree m)).1
  have d0 := d_pos ((mul_nonneg (by omega : 0 ≤ C) (by omega : 0 ≤ b)).trans ha) (band_pos hz)
  have d1 := pos_lower (pos_mono ha d0)
  have d2 := cut_lower N d1
  have w : C*b+(U-b) ≤ N := by rw [sub_mul,one_mul] at hN; omega
  have r := wH.desc (k-1) (by omega) _ d2 (U-b)
  rw [show b+(U-b)=U by omega,cut_comp w d0] at r
  have r' := wH.desc (k-1) (by omega) _ d1 (U-b)
  rw [show b+(U-b)=U by omega] at r'
  change G.cut U (d (G.cut U (H z))) + G.cut U (H (G.cut N (d z))) = _
  rw [cut_d U (by omega) y,← r,r',← map_add,e]

theorem torus_cap :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b →
      ∀ a N U : ℤ, C*b ≤ a → U+(C-1)*b ≤ N →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z ∈ G.band a N k, G.bd N z = 0 →
        ∃ y ∈ G.band b U (k+1), G.bd U y = G.cut U z := by
  obtain ⟨C,hC,f⟩ := T.torus_additive
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨H,hH⟩ := f b hb
  intro a N U ha hN k hk hkn z hz cyc
  obtain ⟨m,e⟩ := hH a N U ha hN k hk hkn z hz
  rw [cyc,map_zero,map_zero,add_zero] at e
  exact ⟨_,m,e⟩

end WeightedAtlas
end
end HaefligerThurston.WeightedCE
