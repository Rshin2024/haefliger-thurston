import PlusGermData

/-!
# Identification of the positive linear subnerve with BGL⁺

The levelwise positive lists are exactly the lists in the actual
positive determinant subgroup, with the same subspace topology.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
variable {n k : ℕ}

def bundle (A : (barPlus n).obj k) : Lists (preserving n) k where
  val i j := ⟨A.val.val i j,A.property i j⟩
  property := ⟨fun i => Subtype.ext (A.val.property.identity i),
    fun i j l => Subtype.ext (A.val.property.product i j l)⟩

def unbundle (A : Lists (preserving n) k) : (barPlus n).obj k :=
  ⟨⟨fun i j => (A.val i j).val,
    fun i => congrArg Subtype.val (A.property.identity i),
    fun i j l => congrArg Subtype.val (A.property.product i j l)⟩,
    fun i j => (A.val i j).property⟩

def toGroup (n : ℕ) : Diagram.Transform (barPlus n) (bar (preserving n)) where
  app k := ⟨bundle,by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun j => ?_
    apply Continuous.subtype_mk
    have c : Continuous (fun a : (barPlus n).obj k => a.val.val) := by fun_prop
    exact (continuous_apply j).comp ((continuous_apply i).comp c)⟩
  respects _ _ _ := rfl

def fromGroup (n : ℕ) : Diagram.Transform (bar (preserving n)) (barPlus n) where
  app k := ⟨unbundle,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_subtype_val.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))⟩
  respects _ _ _ := rfl

def groupHomeo (n : ℕ) : BGLPlus n ≃ₜ (bar (preserving n)).Space where
  toFun := (toGroup n).realize
  invFun := (fromGroup n).realize
  left_inv z := by induction z using Quot.ind; rfl
  right_inv z := by induction z using Quot.ind; rfl
  continuous_toFun := (toGroup n).realize.continuous
  continuous_invFun := (fromGroup n).realize.continuous

end HaefligerThurston.Geometric.Plus
