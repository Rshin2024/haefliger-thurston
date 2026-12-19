import PlaceSimplicial

/-!
# Repeated copies of entire simultaneous simplices

A common support cap and one finite discard suffice simultaneously for
every phase. Given the corresponding address motion, the endpoint
equality holds for smooth simplices on every parameter, including the
normalization at the last vertex.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid AffinePlot Set Metric Filter Real Assembly Assembly.Address
open ThinArray (Weight Witness Simplex PlotOver)

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)} {A : Weight (All I)}
    {L D : S → ℝ} {R : Phases a} {h : Schedule a A.val L D}

def copyWeight (h : Schedule a A.val L D) (R : Phases a) : Weight (Nodes R) where
  val := weight R A.val
  positive _ := A.positive _
  proper := (h.cost.multiplicity R).1

lemma copy_tendsto (h : Schedule a A.val L D) (R : Phases a) :
    Tendsto (Rates.Copies.source (N:=Phases.len R)) cofinite cofinite := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨b,hb⟩ := ((show sᶜ.Finite from hs).image A.val).exists_le
  apply ((copyWeight h R).proper b).subset
  intro i hi
  exact hb _ ⟨_,hi,rfl⟩

lemma phase_suitable (h : Schedule a A.val L D) (R : Phases a) :
    (phase h R).Suitable (copyWeight h R) := by
  refine ⟨rfl,fun _ => gap_pos _ _,?_⟩
  have he := (Rates.Cost.constant (weight R A.val) 2 (by norm_num)).mul
    (h.cost.radius_cost.copy (Rates.Copies.source (N:=Phases.len R)))
    (fun _ => div_nonneg zero_le_one (radius_pos _).le)
  apply he.smaller
  intro i
  change 1 / (radius _ / 2) ≤ 2 * (1 / radius _)
  rw [div_div_eq_mul_div]
  simp only [one_mul,mul_one_div]
  exact le_rfl

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {K : ℝ}

def replicate (h : Schedule a A.val L D) (R : Phases a)
    (σ : Simplex A ℝ (F × P) n) : Simplex (copyWeight h R) ℝ (F × P) n := by
  refine ⟨σ.val ∘ Rates.Copies.source,?_⟩
  obtain ⟨w,hw⟩ := σ.property
  let f := Rates.Copies.source (N:=Phases.len R)
  let v : Witness (copyWeight h R) :=
    ⟨w.val ∘ f,fun _ => w.nonneg _,fun M hm => (copy_tendsto h R).eventually (w.faster M hm)⟩
  obtain ⟨r,hr,hR⟩ := hw.supports
  obtain ⟨u,hu,he⟩ := hw.smooth
  refine ⟨v,⟨u ∘ f,?_,(copy_tendsto h R).eventually he⟩,r,hr,fun _ => hR _⟩
  refine ⟨fun _ => hu.smooth _,?_⟩
  intro n
  obtain ⟨b,hb,hk⟩ := hu.norm n
  exact ⟨_,hb.copy f,fun _ => hk _⟩

theorem fit_copies (h : Schedule a A.val L D) (σ : Simplex A ℝ (F × P) n) :
    ∃ (K : ℝ) (U : Set (All I)), 1 ≤ K ∧ U ∈ cofinite ∧
      ∀ R : Phases a, ∃ τ : Resident (phase h R) (copyWeight h R) F P K n,
        τ.family = replicate h R (ThinArray.Simplex.mask U σ) := by
  obtain ⟨w,hw⟩ := σ.property
  obtain ⟨r,hr,hR⟩ := hw.supports
  let U := {i | exp (-w.val i)*r ≤ gap a i}
  refine ⟨max r 1,U,le_max_right ..,h.clearance w.faster hr,?_⟩
  intro R
  refine ⟨⟨replicate h R (ThinArray.Simplex.mask U σ),?_⟩,rfl⟩
  intro i t
  change Fixes (window _ _ _ (gap a i.source)) (((ThinArray.Simplex.mask U σ).val i.source).val t)
  by_cases hi : i.source ∈ U
  · rw [ThinArray.Simplex.mask_mem hi]
    exact ThinArray.fixes_le (hR _ _) (Set.prod_mono
      (closedBall_subset_closedBall hi) (closedBall_subset_closedBall (le_max_left ..)))
  · rw [ThinArray.Simplex.mask_out hi,ThinArray.constant_value]
    exact fun _ _ => rfl

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ P]

theorem plot_step (hK : 1 ≤ K) {σ : Simplex A ℝ (F × P) n}
    {τ : Resident (phase h R) (copyWeight h R) F P K n}
    (ht : τ.family = replicate h R σ)
    {U : Set (All I × ℕ)} (hu : U ⊆ Route.start (Phases.len R))
    {c : ℝ} (hc : ∀ u ∈ U, Phases.delta R u = c)
    {o : S} {g : Diff (Space F P)} (hg : Carries K (L o) (D o) c g) :
    Stairs.transport g ((Resident.mask (Subtype.val ⁻¹' U) τ).output (phase_suitable h R) hK o) =
      (Resident.mask (Subtype.val ⁻¹' (Address.next '' U)) τ).output (phase_suitable h R) hK o := by
  apply Plot.ext
  intro t
  have hx : Repeats (τ.sample (phase_suitable h R) t) := by
    intro i j e
    change (τ.family.val i).val t = (τ.family.val j).val t
    rw [ht]
    change (σ.val i.source).val t = (σ.val j.source).val t
    rw [e]
  rw [Stairs.transport_apply]
  change g * (phase h R).gather hK ((Resident.mask _ τ).sample _ t) o * g⁻¹ =
    (phase h R).gather hK ((Resident.mask _ τ).sample _ t) o
  erw [Resident.mask_sample,Resident.mask_sample]
  exact transport_next hK hx hu hc hg

end HaefligerThurston.Placement
