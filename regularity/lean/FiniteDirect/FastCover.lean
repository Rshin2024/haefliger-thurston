import FiniteDirect.Order
import FiniteDirect.FastMass

/-! Subordinate weights on the simplex boundary represented by ambient
smooth germs along a map into an i-dimensional coordinate plane. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped ContDiff Topology Classical
open Set Filter

variable {i n : ℕ} {J : Type}

namespace Grid.Partition
variable {X : Type} [TopologicalSpace X] {V : J → Set X} (P : Partition i V) (hi : i < n)

/-- Keep a color's smooth share on its own open box and use zero elsewhere.
Near a switch between formulas the corresponding share is locally zero. -/
def weight (b : P.κ) (x : X) : Model n → ℝ :=
  if x ∈ P.U b then share hi (P.color b) else 0

lemma smooth (b : P.κ) (x : X) : ContDiff ℝ FiniteDirect.order (P.weight hi b x) := by
  rw [weight]
  split
  · exact share_smooth _ _
  exact contDiff_const

omit [FiniteDirect.Regularity] in
lemma off (b : P.κ) (x : X) (h : x ∉ V (P.lab b)) :
    P.weight hi b x =ᶠ[𝓝 (P.location x)] 0 := by
  rw [weight,ite_eq_right (fun hx => h (P.refines b hx))]

omit [FiniteDirect.Regularity] in
lemma nonneg (b : P.κ) (x : X) : 0 ≤ P.weight hi b x (P.location x) := by
  rw [weight]
  split
  · exact share_nonneg _ _ _
  exact le_rfl

lemma agree (b : P.κ) (x : X) :
    ∀ᶠ y in 𝓝 x, P.weight hi b x =ᶠ[𝓝 (P.location y)] P.weight hi b y := by
  by_cases hb : x ∈ P.U b
  · filter_upwards [(P.opened b).mem_nhds hb] with y hy
    rw [weight,weight,ite_eq_left hb,ite_eq_left hy]
  rw [weight,ite_eq_right hb]
  by_cases hd : ∃ d, P.color d = P.color b ∧ x ∈ P.U d
  · obtain ⟨d,he,hx⟩ := hd
    filter_upwards [(P.opened d).mem_nhds hx] with y hy
    have hn : y ∉ P.U b := fun h => hb ((P.same hy h he) ▸ hx)
    rw [weight,ite_eq_right hn]
  have hz : coordinate hi (P.color b) (P.location x) = 0 := by
    rw [P.location_coord]
    exact P.mass_zero _ _ (fun d he hx => hd ⟨d,he,hx⟩)
  have hu := (share_off hi _ hz).eventuallyEq_nhds
  filter_upwards [(P.location.continuousAt x).eventually hu] with y hy
  rw [weight]
  split
  · exact hy.symm
  exact EventuallyEq.rfl

lemma by_color (c : Fin (i+1)) (x : X) :
    (∑ b, if c = P.color b then P.weight hi b x (P.location x) else 0) =
      share hi c (P.location x) := by
  by_cases h : ∃ b, P.color b = c ∧ x ∈ P.U b
  · obtain ⟨b,rfl,hb⟩ := h
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, weight, ite_eq_left hb]
    intro d _ hd
    split
    · rename_i he
      have hn : x ∉ P.U d := fun hx => hd (P.same hx hb he.symm)
      rw [weight,ite_eq_right hn,Pi.zero_apply]
    rfl
  have hz : coordinate hi c (P.location x) = 0 := by
    rw [P.location_coord]
    exact P.mass_zero _ _ (fun d he hx => h ⟨d,he,hx⟩)
  rw [(share_off hi _ hz).eq_of_nhds,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro b _
  split
  · rename_i he
    have hn : x ∉ P.U b := fun hx => h ⟨b,he.symm,hx⟩
    rw [weight,ite_eq_right hn,Pi.zero_apply]
  rfl

lemma total (x : X) : ∑ b, P.weight hi b x (P.location x) = 1 := by
  calc
    _ = ∑ c, ∑ b, if c = P.color b then P.weight hi b x (P.location x) else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    _ = ∑ c, share hi c (P.location x) := Finset.sum_congr rfl (fun c _ => P.by_color hi c x)
    _ = 1 := share_sum _ _

end Grid.Partition

/-- This includes i = 0, with a single color and the constant coordinate zero. -/
theorem cover (hi : i < n) (V : J → Set (Hur.SphereGlue.Edge i))
    (ho : ∀ j, IsOpen (V j)) (hc : univ ⊆ ⋃ j, V j) : Nonempty (Cover V n) := by
  obtain ⟨P⟩ := Grid.edge_partition V ho hc
  exact ⟨{ κ := P.κ
           lab := P.lab
           r := P.location
           inside := P.located
           weight := P.weight hi
           smooth := P.smooth hi
           agree := P.agree hi
           off := P.off hi
           nonneg := P.nonneg hi
           total := P.total hi }⟩

end FiniteOrderTools.FiniteGerms.Fast
