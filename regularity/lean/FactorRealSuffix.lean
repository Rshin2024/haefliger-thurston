import FactorRealInverse

/-!
# Uniform suffix estimates from the actual cumulative maps

Each suffix telescopes to Q_m ∘ Q_j⁻¹. Its displacement has a tame
bound in every order above the finite starting order. The same
smallness threshold suffices at every one of those orders.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Concrete
open scoped ContDiff

namespace Coordinates

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

theorem cutoff_total {ψ : Space I → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g → HasCompactSupport g →
      total μ r (ψ • g) ≤ D * total μ r g := by
  choose C hC h using fun k => cutoff_norm μ hs hk k
  refine ⟨∑ k ∈ Finset.range (r+1), C k,Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro g hg hkg
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk =>
    (h k g hg hkg).trans (mul_le_mul_of_nonneg_left
      (total_mono μ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _) (hC k))

theorem cumulative_total (a : Atlas (Space I)) (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ i : Fin (a.m+1), total μ r (a.ψ i.val • g) ≤ D * total μ r g := by
  choose C hC h using fun i : Fin (a.m+1) => cutoff_total μ
    (a.ψ_contDiff i.val) (a.ψ_compact i.val) r
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro g hg hkg i
  exact (h i g hg hkg).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)) (total_nn ..))

/-- Tame high-order bounds for composing an arbitrary supported g with
the inverse. Input sizes on both maps are explicit. -/
theorem inverse_product_order {r : ℕ} (hr : 3 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f g : Space I → Space I} {T : Space I ≃ₜ Space I} {E : ℝ},
      SmallMap T f → WithinTwo f → ContDiff ℝ ∞ g → WithinTwo g →
      Second f E → Second (invMove T) E → Second g E → orderNorm μ 3 (invMove T) ≤ E →
      (∀ x, ‖fderiv ℝ g x‖ ≤ 1) →
      orderNorm μ r (invMove T + g ∘ T.symm) ≤ C * (E + total μ r f + total μ r g) := by
  obtain ⟨P,hP,hp⟩ := reverse_tame μ hr.le
  obtain ⟨Q,hQ,hq⟩ := reverse_tame μ (by omega : 3 ≤ r-1)
  obtain ⟨R,hR,he⟩ := compose_endpoints μ (by norm_num : (1:ℝ) ≤ 2) hr
  have hP' := zero_le_one.trans hP
  have hQ' := zero_le_one.trans hQ
  refine ⟨1+2*P+2*R*Q,by linarith [mul_nonneg hR hQ'],?_⟩
  intro f g T E ht hs hg hs' hf hu h₂ h₃ hd
  let B := E + total μ r f + total μ r g
  have hE := (order_nn ..).trans h₃
  have hB : 0 ≤ B := add_nonneg (add_nonneg hE (total_nn ..)) (total_nn ..)
  have hEB : E ≤ B := (le_add_of_nonneg_right (total_nn ..)).trans
    (le_add_of_nonneg_right (total_nn ..))
  have hgB : total μ r g ≤ B := le_add_of_nonneg_left (add_nonneg hE (total_nn ..))
  have htop := hp ht hs hf hu h₃
  have htop' := hq ht hs hf hu h₃
  have hb : E + total μ r f ≤ B := le_add_of_nonneg_right (total_nn ..)
  have h₁ : orderNorm μ r (invMove T) ≤ P*B :=
    htop.trans (mul_le_mul_of_nonneg_left hb hP')
  have h₀ : orderNorm μ (r-1) (invMove T) ≤ Q*B :=
    htop'.trans (mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl (total_mono μ (by omega : r-1 ≤ r) _)).trans hb) hQ')
  have hQB : B ≤ Q*B := le_mul_of_one_le_left hB hQ
  have ht' := ht.reverse_change hs
  have hz := he ht' hg hs' (h₂.mono (hEB.trans hQB)) (hu.mono (hEB.trans hQB))
    ((order_le_total μ (by omega : r-1 ≤ r) g).trans (hgB.trans hQB)) h₀ hd
  have hgn := (order_le_total μ le_rfl g).trans (hgB.trans hQB)
  apply (order_add μ (hg.comp ht.inverse) ht.inv_smooth
    (hs'.compact.comp_homeomorph T.symm) ht'.inside.compact r).trans
  change _ ≤ (1+2*P+2*R*Q)*B
  linarith only [hz,h₁,mul_le_mul_of_nonneg_left hgn hR,hB]

end Coordinates

namespace Geometry.Data

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g)

def suffix (i : Fin (a.m+1)) : Disk (Space I) := b.qDisk (Fin.last a.m) * (b.qDisk i)⁻¹

omit [DecidableEq I] in
lemma cumulative_small (i : Fin (a.m+1)) : SmallMap (b.Q i) (a.ψ i.val • g) :=
  ⟨b.value i,(a.ψ_contDiff _).smul b.smooth,(b.Qs i).2,fun x => (b.diff _ x).trans b.εsmall⟩

include b in
omit [DecidableEq I] in
lemma cumulative_support (i : Fin (a.m+1)) : WithinTwo (a.ψ i.val • g) := by
  intro x hx
  change a.ψ i.val x • g x = 0
  rw [b.g_radius_two _ hx,smul_zero]

omit [DecidableEq I] in
lemma suffix_displacement (i : Fin (a.m+1)) :
    displacement (b.suffix i) = invMove (b.Q i) + g ∘ (b.Q i).symm := by
  funext x
  change b.Q (Fin.last a.m) ((b.Q i).symm x) - x = ((b.Q i).symm x - x) + g ((b.Q i).symm x)
  rw [(b.endpoints _).2]
  abel

omit [DecidableEq I] in
lemma suffix_support (i : Fin (a.m+1)) : WithinTwo (displacement (b.suffix i)) := by
  intro x hx
  have hq (j : Fin (a.m+1)) : b.Q j x = x := by
    rw [b.value,b.g_radius_two x hx,smul_zero,add_zero]
  have hi : (b.Q i).symm x = x := (b.Q i).symm_apply_eq.mpr (hq i).symm
  change b.Q (Fin.last a.m) ((b.Q i).symm x) - x = 0
  rw [hi,hq,sub_self]

variable [Nonempty I]

theorem suffix_order (a : Atlas (Space I)) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ r : ℕ, 2*bottom I < r → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g),
        W * total μ (2*bottom I) g ≤ 1 → ∀ i : Fin a.m,
        orderNorm μ r (displacement (b.suffix i.castSucc)) ≤ C * total μ r g := by
  obtain ⟨K,hK,hg⟩ := low_source μ
  obtain ⟨U,hU,hu⟩ := pieces_exist a (bottom I)
  obtain ⟨B,hB,hb⟩ := reverse_base μ (zero_le_one.trans hU)
  let W := B*K
  have hk := zero_le_one.trans hK
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hB hK
  have hW' := zero_le_one.trans hW
  refine ⟨W,hW,?_⟩
  intro r hr
  obtain ⟨D,hD,hd⟩ := cumulative_total μ a r
  obtain ⟨C,hC,hc⟩ := inverse_product_order μ (by unfold bottom at hr; omega : 3 < r)
  have hC' := zero_le_one.trans hC
  refine ⟨C*(W+D+1),one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_left (by positivity)),?_⟩
  intro δ η ε g b he i
  let E := K * total μ (2*bottom I) g
  have hn : 0 ≤ E := mul_nonneg hk (total_nn ..)
  have he' : B*E ≤ 1 := by rw [← mul_assoc]; exact he
  have hel : E ≤ B*E := le_mul_of_one_le_left hn hB
  have h₀ := hg g b.smooth b.g_radius_two
  have hp := hu g b.smooth E hn h₀
  have hi := b.cumulative_small i.castSucc
  have hs := b.cumulative_support i.castSucc
  obtain ⟨h₁,h₂,h₃⟩ := hb hi hs hn he' (fun j hj x =>
    (hp i j (by unfold bottom; omega) x).1)
  have h₄ : Second g (B*E) :=
    fun x => le_min ((h₀ 2 (by unfold bottom; omega) x).trans (hel.trans he'))
      ((h₀ 2 (by unfold bottom; omega) x).trans hel)
  have h₅ (x : Space I) : ‖fderiv ℝ g x‖ ≤ 1 :=
    (hg.deriv b.smooth b.g_radius_two x).trans (hel.trans he')
  rw [b.suffix_displacement]
  apply (hc hi hs b.smooth b.g_radius_two h₁ h₂ h₄ h₃ h₅).trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC'
  rw [add_mul,one_mul,add_mul]
  have hh : B*E ≤ W * total μ r g := by
    unfold E W
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (total_mono μ hr.le g) hW'
  exact add_le_add (add_le_add hh (hd g b.smooth b.g_compact _)) le_rfl

end Geometry.Data
end HaefligerThurston.Factor
