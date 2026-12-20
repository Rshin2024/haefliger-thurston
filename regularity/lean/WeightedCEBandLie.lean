import WeightedCEComparison

/-!
# The actual truncated Lie algebra

A representative is a field in the image of the upper mask on the
positive subspace. The bracket is computed before cutting. The low
part of the Jacobi identity survives all intermediate cuts.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
    {a b r N U : ℤ} {x y : L}

lemma lower_pair (hx : x ∈ G.lower a) (hy : y ∈ G.lower b) :
    ⁅x,y⁆ ∈ G.lower (a+b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,mx⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t,ht,my⟩ := hy
      exact pure_lower (by omega : a+b ≤ r+t) (G.bracket r t x mx y my)
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul r _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ _ ih
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ _ ih

lemma mask_twice (le : U ≤ N) (hx : x ∈ G.lower a) : G.mask U (G.mask N x) = G.mask U x := by
  have e := cut_comp le (lower_pos (single_mem hx))
  rw [cut_single,cut_single,cut_single,ExteriorAlgebra.ι_inj] at e
  exact e

lemma mask_bracket_lower (N : ℤ) (ha : 0 ≤ a) (hx : x ∈ G.lower a) (hy : y ∈ G.lower a) :
    G.mask N ⁅G.mask N x,G.mask N y⁆ = G.mask N ⁅x,y⁆ := by
  have h := cut_d N ha (lower_pos (join_mem (single_mem hx) (single_mem hy)))
  rw [cut_mul,cut_single,cut_single,d_pair,d_pair,cut_single,cut_single,ExteriorAlgebra.ι_inj] at h
  exact h

def carrier (G : Grading L) (a N : ℤ) := (G.lower a).map (G.mask N)

def Slice (G : Grading L) (a N : ℤ) (_ha : 0 ≤ a) := ↥(G.carrier a N)

namespace Slice

variable {ha : 0 ≤ a}

instance : AddCommGroup (Slice G a N ha) := inferInstanceAs (AddCommGroup ↥(G.carrier a N))
instance : Module ℚ (Slice G a N ha) := inferInstanceAs (Module ℚ ↥(G.carrier a N))

def incl : Slice G a N ha →ₗ[ℚ] L := (G.carrier a N).subtype

lemma incl_mem (x : Slice G a N ha) : incl x ∈ G.carrier a N := x.property

lemma incl_injective : Function.Injective (incl : Slice G a N ha →ₗ[ℚ] L) := Subtype.val_injective

lemma lower_incl (x : Slice G a N ha) : incl x ∈ G.lower a := by
  obtain ⟨y,hy,e⟩ := incl_mem x
  rw [← e]
  exact mask_lower N hy

lemma fixed (x : Slice G a N ha) : G.mask N (incl x) = incl x := by
  obtain ⟨y,hy,e⟩ := incl_mem x
  rw [← e]
  exact mask_twice le_rfl hy

def bracket (x y : Slice G a N ha) : Slice G a N ha :=
  ⟨G.mask N ⁅incl x,incl y⁆,Submodule.mem_map.mpr
    ⟨_,lower_closes ha _ (lower_incl x) _ (lower_incl y),rfl⟩⟩

lemma incl_bracket (x y : Slice G a N ha) : incl (bracket x y) = G.mask N ⁅incl x,incl y⁆ := rfl

lemma right_cut (x y z : Slice G a N ha) :
    G.mask N ⁅incl x,incl (bracket y z)⁆ = G.mask N ⁅incl x,⁅incl y,incl z⁆⁆ := by
  have e := mask_bracket_lower N ha (lower_incl x)
    (lower_closes ha _ (lower_incl y) _ (lower_incl z))
  rw [fixed] at e
  exact e

lemma left_cut (x y z : Slice G a N ha) :
    G.mask N ⁅incl (bracket x y),incl z⁆ = G.mask N ⁅⁅incl x,incl y⁆,incl z⁆ := by
  have e := mask_bracket_lower N ha
    (lower_closes ha _ (lower_incl x) _ (lower_incl y)) (lower_incl z)
  rw [fixed] at e
  exact e

instance : LieRing (Slice G a N ha) where
  bracket := bracket
  add_lie x y z := by
    apply incl_injective
    change incl (bracket (x+y) z) = incl (bracket x z + bracket y z)
    rw [incl_bracket,map_add,add_lie,map_add,map_add,incl_bracket,incl_bracket]
  lie_add x y z := by
    apply incl_injective
    change incl (bracket x (y+z)) = incl (bracket x y + bracket x z)
    rw [incl_bracket,map_add,lie_add,map_add,map_add,incl_bracket,incl_bracket]
  lie_self x := by
    apply incl_injective
    rw [incl_bracket,lie_self,map_zero,map_zero]
  leibniz_lie x y z := by
    apply incl_injective
    change incl (bracket x (bracket y z)) = incl (bracket (bracket x y) z + bracket y (bracket x z))
    rw [map_add,incl_bracket x (bracket y z),right_cut,incl_bracket (bracket x y) z,
      left_cut,incl_bracket y (bracket x z),right_cut,
      leibniz_lie (incl x) (incl y) (incl z),map_add]

instance : LieAlgebra ℚ (Slice G a N ha) where
  lie_smul r x y := by
    apply incl_injective
    change incl (bracket x (r • y)) = incl (r • bracket x y)
    rw [incl_bracket,map_smul,lie_smul,map_smul,map_smul,incl_bracket]

lemma incl_lie (x y : Slice G a N ha) : incl ⁅x,y⁆ = G.mask N ⁅incl x,incl y⁆ := rfl

end Slice
end
end HaefligerThurston.WeightedCE.Grading
