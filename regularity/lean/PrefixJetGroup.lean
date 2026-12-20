import PrefixJetCode
/-!
# The actual group of fixed nominal Fourier grades

Stage n is the formal quotient by T^(n+2). Shortening is a surjective
group homomorphism. Zero extension is a set section.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus IsNilpotent
open scoped Topology ContDiff

abbrev Radius := { H : ℝ // 1 ≤ H }

structure Stage (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) where
  jet : Jet ι
  valid : Nominal H.val (n+2) jet

namespace Stage
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m k : ℕ}

omit [DecidableEq ι] in
@[ext] lemma ext {x y : Stage ι H n} (e : x.jet = y.jet) : x = y := by
  cases x;cases y;congr

lemma detect {x y : Stage ι H n} (e : code n x.jet = code n y.jet) : x = y :=
  ext (code_injective x.valid y.valid e)

instance : Group (Stage ι H n) where
  mul x y := ⟨bch n x.jet y.jet,Nominal.mul H.property x.valid y.valid⟩
  one := ⟨0,Nominal.zero ι _ _⟩
  inv x := ⟨-x.jet,x.valid.neg⟩
  mul_assoc x y z := by
    apply detect
    change code n (bch n (bch n x.jet y.jet) z.jet) = code n (bch n x.jet (bch n y.jet z.jet))
    rw [code_product le_rfl H.property (Nominal.mul H.property x.valid y.valid) z.valid,
      code_product le_rfl H.property x.valid (Nominal.mul H.property y.valid z.valid),
      code_product le_rfl H.property x.valid y.valid,code_product le_rfl H.property y.valid z.valid,
      mul_assoc]
  one_mul x := by
    apply detect
    change code n (bch n 0 x.jet) = _
    rw [code_product le_rfl H.property (Nominal.zero _ _ _) x.valid,code_zero,mul_one]
  mul_one x := by
    apply detect
    change code n (bch n x.jet 0) = _
    rw [code_product le_rfl H.property x.valid (Nominal.zero _ _ _),code_zero,one_mul]
  inv_mul_cancel x := by
    apply detect
    change code n (bch n (-x.jet) x.jet) = code n 0
    rw [code_product le_rfl H.property x.valid.neg x.valid,code_zero,code_negative x.valid]

@[simp] lemma one_jet : (1:Stage ι H n).jet = 0 := rfl
@[simp] lemma mul_jet (x y : Stage ι H n) : (x*y).jet = bch n x.jet y.jet := rfl
@[simp] lemma inv_jet (x : Stage ι H n) : x⁻¹.jet = -x.jet := rfl

omit [DecidableEq ι] in
def trim (e : m ≤ n) (x : Stage ι H n) : Stage ι H m where
  jet a := if a ∈ Ico 1 (m+2) then x.jet a else 0
  valid := by
    constructor
    · intro a ha
      rw [ite_eq_left ha]
      exact x.valid.layer a (mem_Ico.mpr (by rw [mem_Ico] at ha;omega))
    · intro a ha;rw [ite_eq_right ha]

omit [DecidableEq ι] in
lemma trim_in (e : m ≤ n) (x : Stage ι H n) (a : ℕ) (ha : a ∈ Ico 1 (m+2)) :
    (trim e x).jet a = x.jet a := ite_eq_left ha

lemma trim_code (e : m ≤ n) (x : Stage ι H n) : code m (trim e x).jet = code m x.jet :=
  code_equal (trim_in e x)

def lower (H : Radius) (ι : Type) [Fintype ι] [DecidableEq ι] (e : m ≤ n) :
    Stage ι H n →* Stage ι H m :=
  MonoidHom.mk' (trim e) (fun x y => by
    apply detect
    rw [trim_code,mul_jet,mul_jet,code_product e H.property x.valid y.valid,
      code_product le_rfl H.property (trim e x).valid (trim e y).valid,trim_code,trim_code])

lemma lower_in (e : m ≤ n) (x : Stage ι H n) (a : ℕ) (ha : a ∈ Ico 1 (m+2)) :
    (lower H ι e x).jet a = x.jet a := trim_in e x a ha

lemma lower_comp (a : k ≤ m) (b : m ≤ n) (x : Stage ι H n) :
    lower H ι a (lower H ι b x) = lower H ι (a.trans b) x := by
  apply detect;apply code_equal
  intro j hj
  have he := mem_Ico.mp hj
  rw [lower_in a _ _ hj,lower_in b _ _ (mem_Ico.mpr (by omega)),lower_in (a.trans b) _ _ hj]

omit [DecidableEq ι] in
def pad (e : m ≤ n) (x : Stage ι H m) : Stage ι H n where
  jet := x.jet
  valid := by
    constructor
    · intro a _
      by_cases ha : a ∈ Ico 1 (m+2)
      · exact x.valid.layer a ha
      · rw [x.valid.outside a ha];exact Cube.zero _ _
    · intro a ha
      exact x.valid.outside a (by rw [mem_Ico] at *;omega)

lemma lower_pad (e : m ≤ n) (x : Stage ι H m) : lower H ι e (pad e x) = x := by
  apply detect;apply code_equal
  intro a ha
  exact lower_in e (pad e x) a ha

lemma lower_onto (H : Radius) (ι : Type) [Fintype ι] [DecidableEq ι] (e : m ≤ n) :
    Function.Surjective (lower H ι e) := fun x => ⟨pad e x,lower_pad e x⟩

def sectionOf (H : Radius) (n : ℕ) (t : ℝ) (g : Torus.Field ι) : Stage ι H n :=
  ⟨Taylor.canonical n t H.val g,canonical_nominal n t (zero_le_one.trans H.property) g⟩

lemma section_id (H : Radius) (n : ℕ) (t : ℝ) : sectionOf H n t (id:Torus.Field ι) = 1 :=
  ext (Taylor.canonical_id n t (zero_le_one.trans H.property))

end Stage
end HaefligerThurston.Prefix.Graded
