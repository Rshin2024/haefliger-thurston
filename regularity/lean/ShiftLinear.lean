import ShiftGrowth

/-!
# The translated layouts in arbitrary linear coordinates

The compression and both linear coordinate maps are fixed on compact
sets before the slot index is selected.
-/

noncomputable section
namespace HaefligerThurston.Shifts.Product
open Set Metric
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (e : (Plane × E) ≃L[ℝ] V)
  (D : Set V) (J : Diff V)

def grid : Layout (Diff V) V where
  region := D
  J := J
  R := linearChange e (row E)
  T := linearChange e (col E)
  commute := (commute E).map (linearChange e)

lemma grid_eq (i : Index) :
    (grid e D J).H i = linearChange e (translated E i) * J := by
  rw [translated,map_mul,map_pow,map_pow]
  rfl

lemma grid_action (i : Index) :
    act ((grid e D J).H i) =
      e ∘ (act (translated E i) ∘ (e.symm ∘ act J)) := by
  rw [grid_eq]
  rfl

lemma grid_inv_action (i : Index) :
    act ((grid e D J).H i)⁻¹ =
      (act J⁻¹ ∘ e) ∘ (act (translated E i)⁻¹ ∘ e.symm) := by
  rw [grid_eq,mul_inv_rev,← map_inv]
  rfl

lemma in_coordinates (i : Index) (x : V) :
    e.symm (act ((grid e D J).H i) x) = translated E i • e.symm (act J x) := by
  rw [grid_action,Function.comp_apply,e.symm_apply_apply]
  rfl

variable {e D J}

lemma grid_inside (h : MapsTo (e.symm ∘ act J) D (target E))
    (i : Index) {x : V} (hx : x ∈ D) :
    act ((grid e D J).H i) x ∈ e '' closedBall (0:Plane × E) 1 := by
  rw [grid_action]
  exact ⟨_,translate_inside E i (h hx),rfl⟩

lemma grid_forward (h : MapsTo (e.symm ∘ act J) D (target E)) (hd : IsCompact D) :
    Along D (fun _ p => p) (fun i => act ((grid e D J).H i)) := by
  let f := e.symm ∘ act J
  let g := fun i => act (translated E i)
  have hf : ContDiff ℝ ∞ f := e.symm.contDiff.comp (smooth J)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun _ => smooth _
  have ha : Along D (fun _ p => p) (fun _ => f) :=
    Along.fixed hf hd (fun _ _ hp => hp)
  have hb : Along D (fun _ p => f p) g :=
    fun n => ⟨_,bound_moderate n,fun i _ hp => translate_bound i n (h hp)⟩
  have hc : Along D (fun i p => g i (f p)) (fun _ => ⇑e) :=
    Along.fixed e.contDiff (isCompact_closedBall ..) (fun i _ hp => translate_inside E i (h hp))
  simp_rw [grid_action]
  exact (ha.comp hb (fun _ => hf) hg).comp hc (fun i => (hg i).comp hf) (fun _ => e.contDiff)

lemma grid_backward (h : MapsTo (e.symm ∘ act J) D (target E)) :
    Along D (fun i p => act ((grid e D J).H i) p) (fun i => act ((grid e D J).H i)⁻¹) := by
  let y := fun i p => act ((grid e D J).H i) p
  let g := fun i => act (translated E i)⁻¹
  let f := act J⁻¹ ∘ e
  have hf : ContDiff ℝ ∞ f := (smooth J⁻¹).comp e.contDiff
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun _ => smooth _
  have ha : Along D y (fun _ => ⇑e.symm) :=
    Along.fixed e.symm.contDiff ((isCompact_closedBall ..).image e.continuous)
      (fun i _ hp => grid_inside h i hp)
  have hb : Along D (fun i p => e.symm (y i p)) g := by
    intro n
    refine ⟨_,bound_moderate n,?_⟩
    intro i p hp
    dsimp only [y]
    rw [in_coordinates]
    exact inverse_bound i n (h hp)
  have hc : Along D (fun i p => g i (e.symm (y i p))) (fun _ => f) := by
    apply Along.fixed hf (isCompact_closedBall (0:Plane × E) 1)
    intro i p hp
    unfold y g
    rw [in_coordinates,act,inv_smul_smul]
    exact target_inside E (h hp)
  simp_rw [grid_inv_action]
  exact (ha.comp hb (fun _ => e.symm.contDiff) hg).comp hc
    (fun i => (hg i).comp e.symm.contDiff) (fun _ => hf)

theorem grid_charts (h : MapsTo (e.symm ∘ act J) D (target E))
    (hd : IsCompact D) (hc : Convex ℝ D) :
    Charts (grid e D J) where
  closed := hd.isClosed
  convex := hc
  bounded := by
    refine ⟨‖e.toContinuousLinearMap‖ * 1,?_⟩
    intro i
    rintro q ⟨x,hx,rfl⟩
    obtain ⟨u,hu,he⟩ := grid_inside h i hx
    rw [← he]
    exact linear_region e 1 hu
  disjoint := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    have hv := congrArg (⇑e.symm) he
    rw [in_coordinates,in_coordinates] at hv
    exact hij (translate_index E (h hp) (h hq) hv.symm)
  derivative := controlled_along (grid_forward h hd) (grid_backward h)

end HaefligerThurston.Shifts.Product
