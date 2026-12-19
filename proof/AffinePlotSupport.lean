import AffinePlotTower

/-!
# Support control in the original Euclidean ball

The subdivision trace, the normalization trace and the straightening
prisms use no additional room in the spatial variables. This includes
the chains witnessing the homology of the two representatives.
-/
noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Refinement.Tuples Finsupp Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m b p k : ℕ} {σ : Plot E n}

def confined (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b n : ℕ) :=
  supported ℤ ℤ (Bounded b : Plot E n → Prop)

lemma confined_atom (h : Bounded b σ) : atom σ ∈ confined E b n :=
  single_mem_supported ℤ 1 h

lemma confined_render {X : Type} (F : (Fin (m+1) → X) → Plot E m)
    (h : ∀ v, Bounded b (F v)) (z : Raw X) :
    render (fun v => atom (F v)) z ∈ confined E b m := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | neg _ ih => rw [map_neg]; exact Submodule.neg_mem _ ih
  | add _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | of l =>
    change render _ (word l) ∈ _
    by_cases e : l.length = m+1
    · obtain ⟨v,rfl⟩ := vector_of_length l e
      rw [render_vector]
      exact confined_atom (h v)
    · rw [render_zero _ e]
      exact Submodule.zero_mem _

lemma confined_draw (h : Bounded b σ) (m : ℕ) (z : Raw (Point n)) :
    draw σ m z ∈ confined E b m := confined_render σ.pull (fun _ => h.pull _) z

lemma confined_normalize {v : Chain E n} (h : v ∈ confined E b n) :
    normalizePlots n v ∈ confined E b n := by
  apply supported_linear
  intro σ hσ
  change normalizePlots n (atom σ) ∈ _
  rw [normalizePlots_atom]
  exact confined_draw (h hσ) _ _

lemma confined_section {v : Chain E n} (h : v ∈ confined E b n) :
    traceSection n v ∈ confined E b (n+1) := by
  apply supported_linear
  intro σ hσ
  change traceSection n (atom σ) ∈ _
  rw [traceSection_atom]
  exact confined_draw (h hσ) _ _

lemma confined_split {v : Chain E n} (h : v ∈ confined E b n) (k : ℕ) :
    split n k v ∈ confined E b n := by
  apply supported_linear
  intro σ hσ
  change split n k (atom σ) ∈ _
  rw [split_atom]
  exact confined_draw (h hσ) _ _

lemma confined_mesh {v : Chain E n} (h : v ∈ confined E b n) (k : ℕ) :
    traceMesh n k v ∈ confined E b (n+1) := by
  apply supported_linear
  intro σ hσ
  change traceMesh n k (atom σ) ∈ _
  rw [traceMesh_atom]
  exact confined_draw (h hσ) _ _

variable [FiniteDimensional ℝ E]

lemma Bounded.raw_inside (h : Bounded b σ) (ht : Thin σ) (v : Fin (m+1) → Mark n) (t : Point m) :
    Inside (raw σ v t).val b := by
  intro x hx
  have e (p : Point n) : σ.val p • x = x := h p x hx
  change raw σ v t • x = x
  rw [raw_apply ht,value]
  simp only [e,mix_const,← add_smul,sub_add_cancel,one_smul]

lemma Bounded.sweep_inside (h : Bounded b σ) (ht : Thin σ) (v : Fin (m+1) → Mark n) :
    Bounded b (sweep σ v) := by
  intro t
  have e := (h.raw_inside ht v t).mul (h.raw_inside ht v (last m)).inv
  rw [max_self] at e
  exact e

lemma confined_straight {v : Chain E n} (h : v ∈ confined E b n)
    (ht : ∀ σ ∈ v.support, Thin σ) : traceStraight n v ∈ confined E b (n+1) := by
  apply supported_linear
  intro σ hσ
  change traceStraight n (atom σ) ∈ _
  rw [traceStraight_atom]
  have he : Bounded b σ := h hσ
  exact confined_render (sweep σ) (he.sweep_inside (ht σ hσ)) _

lemma confined_lift_read {v : Chain E n} (h : v ∈ confined E b n)
    (ht : ∀ σ ∈ v.support, Thin σ) : liftBar n (vertexRead n v) ∈ confined E b n := by
  rw [lift_read v ht]
  apply confined_normalize
  apply supported_linear
  intro σ hσ
  change straight n (atom σ) ∈ _
  rw [straight_atom]
  unfold vertices
  rw [← sweep_high (ht σ hσ)]
  have he : Bounded b σ := h hσ
  exact confined_atom (he.sweep_inside (ht σ hσ) _)

theorem confined_comparison {v : Chain E (n+1)} (hv : differential n v = 0)
    (h : v ∈ confined E b (n+1)) (ht : ∀ σ ∈ (split (n+1) k v).support, Thin σ) :
    ∃ u ∈ confined E b (n+2), differential (n+1) u =
      liftBar (n+1) (vertexRead (n+1) (split (n+1) k v)) - v := by
  let x := split (n+1) k v
  have hx := confined_split h k
  have hx₁ := confined_normalize (confined_straight hx ht)
  have hx₂ := confined_section hx
  have hx₃ := confined_mesh h k
  refine ⟨normalizePlots (n+2) (traceStraight (n+1) x) + traceSection (n+1) x +
    traceMesh (n+1) k v,Submodule.add_mem _ (Submodule.add_mem _ hx₁ hx₂) hx₃,?_⟩
  obtain ⟨a,c⟩ := split_cycle v hv k
  have h₁ := traceStraight_boundary _ ht
  have h₂ := traceSection_boundary (split (n+1) k v)
  rw [a,map_zero,add_zero] at h₁ h₂
  unfold x
  rw [map_add,map_add,normalizePlots_boundary,h₁,map_sub,h₂,lift_read _ ht,c,
    sub_add_sub_cancel,sub_add_sub_cancel]

end HaefligerThurston.AffinePlot.Stairs
