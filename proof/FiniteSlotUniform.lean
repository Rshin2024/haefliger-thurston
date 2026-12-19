import FiniteSlotTrees

/-!
# One threshold for every binary template in a finite degree range
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Trees
open Filter Set Metric Topology Diagram Diagram.Grid
open AffinePlot (Param Point domain interpolate mix mix_apply bary)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k : ℕ} {v : Fin (m+1) → Position E k} {a : List (Weight E)}

lemma mass (t : Param m) (x : Fin (m+1) → Point k) :
    ∑ j, interpolate x t j = ∑ j, t j := by
  simp_rw [AffinePlot.interpolate_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,AffinePlot.weights,mul_one]

lemma builds (h : ∀ j, Graphical (v j)) :
    ∃ G : Graph E m k, G.point = parameter v := by
  choose c r he using fun j => (h j).2
  obtain ⟨R,hR⟩ := (finite_range r).exists_le
  let G : Graph E m k := {
    parameter := fun z => mix (fun j => field (v j) z.2) z.1
    reference := interpolate c
    smooth := smooth_mix (fun i => (h i).1.comp contDiff_snd) contDiff_fst
    outside := by
      refine ⟨R,?_⟩
      intro t z hz
      have e : (fun j => field (v j) z) = fun j => (c j).val :=
        funext fun j => congrArg Subtype.val (he j z ((hR _ ⟨j,rfl⟩).trans_lt hz))
      change mix (fun j => field (v j) z) t = _
      rw [e]
      rfl
    total := fun t x => (mass t (fun i => simplex (v i x))).trans (mass t c).symm
    valid := fun t x => (parameter v t x).property }
  exact ⟨G,rfl⟩

lemma parameter_continuous (h : ∀ j, Graphical (v j)) :
    Continuous (Function.uncurry (parameter v)) := by
  obtain ⟨G,e⟩ := builds h
  rw [← e]
  exact G.continuous

def Applied (x : Plot E k) (v : Fin (m+1) → Position E k) :=
  ∃ u : Point m → Equiv.Perm E, Valid u ∧
    ∀ t z, (u t).symm z = (x.val (parameter v t z)).symm z

def Safe (a : List (Weight E)) (p : ℕ) (x : Plot E k) :=
  ∀ m ≤ p, ∀ v : Fin (m+1) → Position E k, (∀ i, v i ∈ trees _ a) → Applied x v

variable [FiniteDimensional ℝ E]

lemma admissible (x : Plot E n) (h : ∀ j, Graphical (v j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin (k+1) → Point n, Graph.Close u δ → Applied (x.pull u) v := by
  obtain ⟨G,e⟩ := builds h
  obtain ⟨δ,hd,he⟩ := G.realize x
  refine ⟨δ,hd,?_⟩
  intro u hu
  obtain ⟨f,hf,hg⟩ := he u hu
  exact ⟨_,hf,fun t z => (hg t z).trans (by rw [e])⟩

lemma templates (x : Plot E n) (h : ∀ w ∈ a, Good w) (m k : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u : Fin (k+1) → Point n, Graph.Close u δ →
      ∀ v : Fin (m+1) → Position E k, (∀ i, v i ∈ trees _ a) → Applied (x.pull u) v := by
  let X := {v : Position E k // v ∈ trees _ a}
  have : Finite X := (trees_finite (X:=Fin (k+1)) a).to_subtype
  have e (v : Fin (m+1) → X) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u : Fin (k+1) → Point n, Graph.Close u δ →
        Applied (x.pull u) (fun j => (v j).val) := by
    obtain ⟨ε,hε,he⟩ := admissible (v:=fun j => (v j).val) x
      (fun j => graphical h (v j).property)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with r hr
    exact fun u hu => he _ (fun i j => (hu i j).trans hr)
  filter_upwards [(eventually_all_finite (finite_univ (α:=Fin (m+1) → X))).mpr
    (fun j _ => e j)] with r hr
  exact fun u hu v hv => hr (fun j => ⟨v j,hv j⟩) (mem_univ _) u hu

theorem uniform (x : Plot E n) (h : ∀ w ∈ a, Good w) (k p : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin (k+1) → Point n, Graph.Close u δ → Safe a p (x.pull u) := by
  have e := (eventually_all_finite (Set.finite_Iic p)).mpr (fun m _ => templates x h m k)
  obtain ⟨δ,hδ,he⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and e).exists
  exact ⟨δ,hδ,fun u hu m hm => he m hm u hu⟩

end HaefligerThurston.FiniteSlot.Trees
