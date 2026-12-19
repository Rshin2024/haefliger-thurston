import PlaceRepairChoice

/-!
# The fitting subcomplex computes the full positive-degree homology

Repair the chosen chain by a finite collection of isotopies. To compare
an already fitting cycle with its image inside the domain, repair its
prism once more while fixing the entire boundary of that prism. The
second repair is allowed to depend on the cycle.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid Shifts ThinArray AffinePlot Filter Set Metric Real Refinement

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} {n m p : ℕ} {r : I → ℝ}

theorem repair_chains (hr : Window a r) {u z : (family a ℝ E).A}
    (hu : u ∈ (family a ℝ E).grade n) (hz : z ∈ (region a E r).fit m) :
    ∃ (p : I → ℝ → Diff (ℝ × E)) (k : Trajectory a p),
      k.action.linear u ∈ (region a E r).fit n ∧
      (∀ j, ∀ x ∈ (region a E r).fit j, k.action.linear x ∈ (region a E r).fit j) ∧
      k.action.linear z = z := by
  obtain ⟨l,hl⟩ := grade_list hu
  obtain ⟨s,hs,hs'⟩ := span_list (M:=family a ℝ E) (n:=m) (P:=fun σ => Fits r σ) hz
  obtain ⟨p,k,hn,hf,he⟩ := repair_list hr l s hs
  refine ⟨p,k,?_,?_,?_⟩
  · apply map_of_span _ hl
    rintro _ ⟨x,hx,rfl⟩
    rw [Model.Map.linear_red]
    exact AddSubgroup.subset_closure ⟨_,hf x hx,rfl⟩
  · intro j x hx
    apply map_of_span _ hx
    rintro _ ⟨σ,hσ,rfl⟩
    rw [Model.Map.linear_red]
    exact AddSubgroup.subset_closure ⟨_,fits_trajectory k hn hσ,rfl⟩
  · apply eq_of_span (f:=k.action.linear) (g:=AddMonoidHom.id _) _ hs'
    rintro _ ⟨x,hx,rfl⟩
    rw [Model.Map.linear_red,he _ hx]
    rfl

theorem repairable (hr : Window a r) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℕ) :
    (region a E r).Repairable (p+1) := by
  intro n u hu
  let R := region a E r
  let X := family a ℝ E
  obtain ⟨_,k,hk,hs,_⟩ := repair_chains hr hu (R.fit 0).zero_mem
  refine ⟨⟨k.action.chain,hk,k.track.prism,k.track.prism,
    fun _ hz => k.track.prism_grade (X.grade_le _ hz),fun _ hz => k.track.prism_boundary hz,?_⟩⟩
  intro z hz
  have he : z ∈ R.fit (p+1) := hz.1
  have hd : X.d z = 0 := hz.2
  have ht := k.track.prism_grade (X.grade_le _ (R.small _ he))
  have e := k.track.prism_boundary (R.small _ he)
  rw [hd,map_zero,add_zero] at e
  have hfit : X.d (k.track.prism z) ∈ R.fit (p+1) := by
    rw [← e]
    exact AddSubgroup.sub_mem _ (hs _ _ he) he
  obtain ⟨_,l,hl,_,hfix⟩ := repair_chains hr ht hfit
  refine ⟨l.action.linear.comp k.track.prism,0,hl,?_⟩
  change k.action.linear z - z =
    X.d (l.action.linear (k.track.prism z)) + (0 : X.A)
  rw [Model.Map.commute,hfix,add_zero]
  exact e

def region_iso (hr : Window a r) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℕ) :
    (region a E r).C.H (p+1) ≃+ (family a ℝ E).complex.H (p+1) :=
  (region a E r).iso (repairable hr E p)

theorem region_detect (hr : Window a r) (low : Lower a ℝ E (p+1)) :
    ((region a E r).masks (masks a ℝ E) (region_masks _ _ _)).Detect (p+1) :=
  (region a E r).detect _ _ (repairable hr E p) (masks_detect low)

end HaefligerThurston.Placement.Linear
