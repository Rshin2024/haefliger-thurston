import ThinPlotFinite
import ThinArrayFactor

/-!
# The affine edge class on thin arrays

The triangle law holds after discarding finitely many slots. The
single-slot filling already proved makes it an exact equality in
the homology of simultaneous smooth chains. The bounded commutator
recipe therefore kills every affine edge class.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Summation

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {a : Weight I} {n : ℕ}

def interpolate (v : Fin (n+1) → arrays a D P) (hv : v (Fin.last n) = 1) :
    Simplex a D P n := by
  classical
  refine ⟨fun i => affine (fun j => (v j).val i),?_⟩
  obtain ⟨w,h⟩ := arrays_common a (Finset.univ.image v)
  refine ⟨w,plot_affine ?_ ?_⟩
  · exact fun j => h _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
  · exact Eventually.of_forall (fun i => by rw [hv]; rfl)

def line (g : arrays a D P) : Simplex a D P 1 := interpolate ![g,1] rfl

def cell (g h : arrays a D P) : Simplex a D P 2 := interpolate ![g*h,h,1] rfl

lemma line_at (g : arrays a D P) (i : I) :
    (line g).val i = bar₁ (g.val i) := by
  change affine (fun j => (![g,1] j).val i) = _
  apply congrArg affine
  funext j
  fin_cases j <;> rfl

lemma cell_at (g h : arrays a D P) (i : I) :
    (cell g h).val i = bar₂ (g.val i) (h.val i) := by
  change affine (fun j => (![g*h,h,1] j).val i) = _
  apply congrArg affine
  funext j
  fin_cases j <;> rfl

lemma eventually_small (g : arrays a D P) : ∀ᶠ i in cofinite, small (g.val i) := by
  obtain ⟨w,h⟩ := arrays_iff.mp g.property
  exact rate_little w.diverge (gauge_sub.mp h.decay.1 1) (by norm_num : (0:ℝ) < 1/100)

lemma line_add (g h : arrays a D P) :
    edgeClass (line (g*h)) = edgeClass (line g) + edgeClass (line h) := by
  have he : ∀ᶠ i in cofinite,
      ((cell g h).face 0).val i = (line h).val i ∧
      ((cell g h).face 1).val i = (line (g*h)).val i ∧
      ((cell g h).face 2).val i = (line g).val i := by
    filter_upwards [eventually_small g,eventually_small h] with i hi hj
    change ((cell g h).val i).face 0 = _ ∧ ((cell g h).val i).face 1 = _ ∧
      ((cell g h).val i).face 2 = _
    rw [cell_at,line_at,line_at,line_at]
    exact bar₂_faces hi hj
  have e := edge_triangle (cell g h)
  rwa [edge_congr (he.mono fun _ h => h.1),edge_congr (he.mono fun _ h => h.2.1),
    edge_congr (he.mono fun _ h => h.2.2)] at e

lemma line_zero (g : arrays a D P) : edgeClass (line g) = 0 := by
  have he : edgeClass (line (1:arrays a D P)) = 0 := by
    have e := line_add (1:arrays a D P) 1
    rw [one_mul] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  obtain ⟨w,hw⟩ := arrays_iff.mp g.property
  obtain ⟨_,hf⟩ := uniform_factor D P
  obtain ⟨W,_,_,hW⟩ := hf hw
  have e : edgeClass (line (val W)) = edgeClass (line g) := by
    apply edge_congr
    filter_upwards [hW] with i hi
    rw [line_at,line_at,hi]
  rw [← e]
  have a₀ := Local.primitive_word (c:=fun _ _ => 0) (f:=fun x => edgeClass (line x))
    he (fun x y => by rw [line_add,add_zero]) W
  have b := Local.primitive_word (c:=fun _ _ => 0)
    (f:=fun _ : arrays a D P => (0:EdgeGroup a D P)) rfl (fun _ _ => by rw [add_zero,add_zero]) W
  exact a₀.trans b.symm

end HaefligerThurston.ThinArray
