import HigherRealTorusUniform

/-! The uniform differential ring and its periodic elements. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Evaluation

variable {ι J : Type} [Fintype ι] [DecidableEq ι]

def ring (ι J : Type) [Fintype ι] [DecidableEq ι] : Subalgebra ℚ (Family ι J) where
  carrier := {f | Tame f}
  add_mem' := fun hf hg => Tame.add hf hg
  mul_mem' := fun hf hg => Tame.mul hf hg
  algebraMap_mem' q := Tame.fixed J (algebraMap ℚ (Fun ι) q)

abbrev R (ι J : Type) [Fintype ι] [DecidableEq ι] := ↥(ring ι J)

def full (ι J : Type) [Fintype ι] [DecidableEq ι] := Jets.family (Data ι J) (Smooth.chart ι)
def deriv (J : Type) (i : ι) : Derivation ℚ (R ι J) (R ι J) :=
  let F : R ι J →ₗ[ℚ] R ι J := {
    toFun f := ⟨(full ι J).d i f.val, Tame.deriv f.property i⟩
    map_add' u v := Subtype.ext (map_add ((full ι J).d i) u.val v.val)
    map_smul' q f := Subtype.ext (map_smul ((full ι J).d i).toLinearMap q f.val) }
  Derivation.mk' (R:=ℚ) (A:=R ι J) (M:=R ι J) F (fun f g =>
    Subtype.ext (Derivation.leibniz ((full ι J).d i) f.val g.val))

def chart (ι J : Type) [Fintype ι] [DecidableEq ι] : Chart ι (R ι J) where
  d := deriv J
  coord i := ⟨(full ι J).coord i,Tame.fixed J ((Smooth.chart ι).coord i)⟩
  commute i j u := Subtype.ext ((full ι J).commute i j u.val)
  onCoord i j := by
    apply Subtype.ext
    change (full ι J).d i ((full ι J).coord j) = _
    rw [(full ι J).onCoord]; split <;> rfl

def time (ι J : Type) [Fintype ι] [DecidableEq ι] : R ι J :=
  ⟨_, Tame.time ι J⟩
def input (ι : Type) [Fintype ι] [DecidableEq ι] (j : J) : R ι J :=
  ⟨_, Tame.input ι j⟩

lemma time_flat (ι J : Type) [Fintype ι] [DecidableEq ι] : Flat (chart ι J) (time ι J) := by
  intro i; apply Subtype.ext; funext p
  exact K_flat p.t.val i

def atData (p : Data ι J) : DiffMap (chart ι J) (Smooth.chart ι) where
  hom := (Pi.evalRingHom _ p).comp (ring ι J).val.toRingHom
  d _ _ := rfl
  coord _ := rfl

def fixed (ι J : Type) [Fintype ι] [DecidableEq ι] : DiffMap (Smooth.chart ι) (chart ι J) where
  hom := {
    toFun f := ⟨_,Tame.fixed J f⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  d _ _ := rfl
  coord _ := rfl

lemma at_time (p : Data ι J) (n : ℕ) : (atData p).hom (time ι J ^ n) = K ι (p.t.val^n) := by
  rw [map_pow,← K_pow];rfl

abbrev Vec (ι J : Type) [Fintype ι] [DecidableEq ι] := ι → R ι J

lemma tame (f : R ι J) : Tame f.val := f.property

lemma time_regular (ι J : Type) [Fintype ι] [DecidableEq ι] :
    IsLeftRegular (time ι J) := by
  intro a b he
  apply Subtype.ext; funext p
  apply Subtype.ext; funext x
  have h := congrArg (fun f : R ι J => value x (f.val p)) he
  exact mul_left_cancel₀ p.t.property.1.ne' h

def IsPer (f : R ι J) := Per f.val

namespace IsPer
variable {f g : R ι J}

lemma time (ι J : Type) [Fintype ι] [DecidableEq ι] : IsPer (TorusCalc.time ι J) :=
  fun _ _ _ => rfl

lemma var (ι : Type) [Fintype ι] [DecidableEq ι] (j : J) : IsPer (input ι j) :=
  fun p => p.per j

lemma zero : IsPer (0 : R ι J) := fun _ _ _ => rfl
lemma one : IsPer (1 : R ι J) := fun _ _ _ => rfl

lemma add (h : IsPer f) (k : IsPer g) : IsPer (f+g) :=
  fun p v x => congrArg₂ (·+·) (h p v x) (k p v x)
lemma sub (h : IsPer f) (k : IsPer g) : IsPer (f-g) :=
  fun p v x => congrArg₂ (·-·) (h p v x) (k p v x)
lemma mul (h : IsPer f) (k : IsPer g) : IsPer (f*g) :=
  fun p v x => congrArg₂ (·*·) (h p v x) (k p v x)
lemma smul (h : IsPer f) (q : ℚ) : IsPer (q • f) :=
  fun p v x => congrArg (q • ·) (h p v x)
lemma pow (h : IsPer f) (n : ℕ) : IsPer (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact one
  | succ n i => rw [pow_succ];exact i.mul h
lemma sum {I : Type} (s : Finset I) {f : I → R ι J} (h : ∀ i ∈ s, IsPer (f i)) :
    IsPer (∑ i ∈ s, f i) := Finset.sum_induction _ _ (fun _ _ a b => a.add b) zero h
lemma diff (h : IsPer f) (i : ι) : IsPer ((chart ι J).d i f) :=
  fun p => (h p).dir (smooth (f.val p)) (unit i)

lemma divide {n : ℕ} (h : IsPer (TorusCalc.time ι J ^ n * f)) : IsPer f := by
  intro p v x
  apply mul_left_cancel₀ (pow_pos p.t.property.1 n).ne'
  have he (y) : value y ((TorusCalc.time ι J ^ n * f).val p) =
      p.t.val^n * (f.val p).val y := by
    change value y ((atData p).hom (TorusCalc.time ι J ^ n * f)) = _
    rw [map_mul,at_time,map_mul,value_K];rfl
  exact ((he _).symm.trans (h p v x)).trans (he _)

end IsPer
end HaefligerThurston.TorusCalc
