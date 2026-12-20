import PlaceReader

/-!
# Actual ordinary and simultaneous assembly packings

Given the low homology vanishing of the source arrays, both packing
homomorphisms are defined on the homology of projected families.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {B : Plan I S} {n p : ℕ} {K L : ℝ} {b : Weight S} {w : Witness b}

lemma output_equal (hB : B.Suitable a) (o : S) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (σ : Resident B a D P K n) (τ : Resident B a D P L n) (h : σ.family = τ.family) :
    σ.output hB hK o = τ.output hB hL o := by
  apply Plot.ext
  intro t
  have he : (σ.sample hB t).val = (τ.sample hB t).val := by
    funext i
    change (σ.family.val i).val t = (τ.family.val i).val t
    rw [h]
  exact congrFun (Plan.gather_independent hK hL _ _ he) o

lemma output_constant (hB : B.Suitable a) (o : S) (hK : 1 ≤ K)
    (σ : Resident B a D P K n) (h : σ.family = Simplex.base) :
    σ.output hB hK o = Plot.constant := by
  apply Plot.ext
  intro t
  have he : σ.sample hB t = 1 := by
    apply Subtype.ext
    funext i
    change (σ.family.val i).val t = 1
    rw [h]
    exact constant_value _
  change B.gather hK (σ.sample hB t) o = _
  rw [he,map_one,constant_value]
  rfl

def ordinaryReader (hB : B.Suitable a) (o : S) :
    Reader B a D P (ordinary (Placement.Space D P)) where
  read hK σ := σ.output hB hK o
  equal hK hL σ τ e := output_equal hB o hK hL σ τ e
  base hK σ h := output_constant hB o hK σ h
  pull hK σ _ := σ.output_pull hB hK _ o

def simultaneousReader (hB : B.Suitable a) (e : w.val = B.L) :
    Reader B a D P (family b (ℝ × D) P) where
  read hK σ := σ.placed hB hK e
  equal hK hL σ τ h := by
    apply Simplex.ext
    intro i
    apply Plot.ext
    intro t
    exact congrArg (fun z => linearChange (regroup D P) (Plot.val z t))
      (output_equal hB i hK hL σ τ h)
  base hK σ h := by
    apply Simplex.ext
    intro i
    apply Plot.ext
    intro t
    change linearChange (regroup D P) ((σ.output hB hK i).val t) = Plot.constant.val t
    rw [output_constant hB i hK σ h,constant_value,map_one,constant_value]
  pull hK σ _ := σ.placed_pull hB hK e _

def ordinaryPacking (hB : B.Suitable a) (o : S) (low : Lower a ℝ (D × P) (p+1)) :
    Assembly.Packing (slots a ℝ (D × P)) (ordinary (Placement.Space D P)).complex (p+1) :=
  (ordinaryReader hB o).packing hB low

def simultaneousPacking (hB : B.Suitable a) (e : w.val = B.L)
    (low : Lower a ℝ (D × P) (p+1)) :
    Assembly.Packing (slots a ℝ (D × P)) (family b (ℝ × D) P).complex (p+1) :=
  (simultaneousReader hB e).packing hB low

end HaefligerThurston.Placement.Linear
