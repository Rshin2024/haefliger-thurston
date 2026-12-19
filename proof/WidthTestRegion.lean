import WidthCutoff

/-!
# Differential jet polynomials over the family algebra

Labels in J are arbitrary and need no finiteness restriction. For each
label we adjoin every multi-index. Support means support of each
coefficient at each value of the parameter, with fixed estimates given
by the family ring. The innermost test region is a fixed half-ball.
-/
noncomputable section
namespace HaefligerThurston.Width
open HaefligerThurston.Jets HaefligerThurston.Sharp MvPolynomial
open Metric Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s t : ℝ}

def testIdeal (ι : Type) [Fintype ι] [DecidableEq ι] : Ideal (Ring ι) :=
  Ideal.comap (moderate ι).val (fiberIdeal fun _ : Param => Smooth.ideal ι (1/2))

lemma test_stable (ι : Type) [Fintype ι] [DecidableEq ι] :
    Stable (chart ι) (testIdeal ι) :=
  fun i f hf p => Smooth.stable ι (1/2) i (f.val p) (hf p)

def fixed (f : Smooth.Fun ι) : Ring ι := ⟨fun _ => f,0,growth_fixed f⟩

def firstPlateau (ι : Type) [Fintype ι] [DecidableEq ι] (hs : 0 ≤ s) :
    Plateau (A:=Ring ι) (testIdeal ι) (ideal ι s) where
  u := fixed (Smooth.strip (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num))
  outer p x hx := Smooth.strip_zero _ _ ((rad_one hs p).trans hx.le)
  inner := by
    intro f hf
    apply Subtype.ext;funext p
    exact (Smooth.plateau ι (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)).inner
      _ (hf p)

def witness (ι : Type) [Fintype ι] [DecidableEq ι] : Ring ι :=
  fixed (Smooth.strip (show (0:ℝ)<1/4 by norm_num) (show (1:ℝ)/4 < 1/2 by norm_num))

lemma witness_mem : witness ι ∈ testIdeal ι :=
  fun _ _ h => Smooth.strip_zero _ _ h.le

lemma witness_square : witness ι * witness ι ≠ 0 := by
  intro h
  have he := congrFun (congrArg Subtype.val h) (⟨1,by constructor <;> norm_num⟩ : Param)
  exact Smooth.bump_square (ι:=ι) (show (0:ℝ)<1/4 by norm_num)
    (show (1:ℝ)/4 < 1/2 by norm_num) he


end HaefligerThurston.Width
