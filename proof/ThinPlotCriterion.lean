import ThinPlotRemove

/-!
# The integral thin-array criterion in each positive degree

Under the lower array hypothesis and the ordinary vanishing in degree
p, a simultaneous p-cycle bounds if its discrete tail cycle bounds.
The converse needs no hypotheses. This compares the full smooth
simplicial model and discrete tail model in exactly the induction range.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Placement.Linear CategoryTheory.Limits Tail

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {p : ℕ}

theorem fill_of_chop (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1)))
    {v : Chains a D P (p+1)} (hv : boundary p v = 0)
    {s : Finset I} {u : Chains a D P (p+2)} (hu : boundary (p+1) u = chop s (p+1) v) :
    ∃ w : Chains a D P (p+2), boundary (p+1) w = v := by
  let M := family a D P
  let z := M.insert (p+1) v
  have hz : z ∈ M.block (p+1) := Model.insert_block _
  have hf : M.bd p v = 0 := hv
  have hd : M.d z = 0 := by unfold z;rw [← Model.insert_bd,hf,map_zero]
  have hc : M.clean z ∈ M.complex.cycles (p+1) :=
    ⟨Model.clean_block hz,show M.d (M.clean z) = 0 by rw [← Model.clean_d,hd,map_zero]⟩
  have he : (Placement.Linear.mask a D P (s:Set I)ᶜ).linear (M.clean z) ∈ M.complex.bounds (p+1) := by
    refine ⟨M.clean (M.insert (p+2) u),Model.clean_block (Model.insert_block _),?_⟩
    change M.d _ = _
    have h₁ : M.bd (p+1) u = chop s (p+1) v := hu
    rw [← Model.clean_d,← Model.insert_bd,h₁,map_clean]
    exact congrArg M.clean (mask_insert s v).symm
  obtain ⟨t,ht,et⟩ := retain_complement low ho s.finite_toSet hc he
  change M.d t = M.clean z at et
  have e := Model.baseCone_formula hz
  rw [hd,map_zero,add_zero] at e
  have h := (M.block (p+2)).add_mem (Model.baseCone_block hz) (M.grade_le _ ht)
  refine ⟨M.extract (p+2) (M.baseCone z+t),?_⟩
  change M.bd _ _ = _
  apply M.insert_injective (p+1)
  rw [Model.insert_bd,Model.insert_extract h,map_add,e,et,sub_add_cancel]

theorem bounds_iff_tail (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1)))
    {v : Chains a D P (p+1)} (hv : boundary p v = 0) :
    (∃ u : Chains a D P (p+2), boundary (p+1) u = v) ↔
      ∃ z ∈ Bar.grade (tails a D P) (p+2), Bar.diff _ z = read (p+1) v := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,read_grade u,read_boundary u⟩
  · rintro ⟨z,_,hz⟩
    obtain ⟨s,u,hu⟩ := cofinite_filling hv hz
    exact fill_of_chop low ho hv hu

theorem tail_of_homology (h : IsZero
    ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) (p+1))) :
    Subsingleton (Bar.Homology (Bar.reduced (tails a D P)) (p+1)) := by
  apply Bar.trivial_of_fill
  intro z hz _ hd
  obtain ⟨x,hx,e⟩ := lift_cycle hz hd
  obtain ⟨u,hu⟩ := homology_iff_fill.mp h x hx
  exact ⟨_,read_grade u,Bar.positive_reduced (read_grade u),
    by rw [read_boundary,hu,e]⟩

theorem homology_iff_tail (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1))) :
    IsZero ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔
      Subsingleton (Bar.Homology (Bar.reduced (tails a D P)) (p+1)) := by
  refine ⟨tail_of_homology,?_⟩
  intro h
  apply homology_iff_fill.mpr
  intro v hv
  apply (bounds_iff_tail low ho hv).mpr
  let z : Bar.cyc (Bar.reduced (tails a D P)) (p+1) :=
    ⟨read _ v,⟨read_grade _,Bar.positive_reduced (read_grade _)⟩,
      show Bar.diff _ (read _ v) = 0 by rw [read_boundary,hv,map_zero]⟩
  obtain ⟨w,hw,_,e⟩ := (Bar.cls_zero z).mp (h.elim _ _)
  exact ⟨w,hw,e⟩

end HaefligerThurston.ThinArray
