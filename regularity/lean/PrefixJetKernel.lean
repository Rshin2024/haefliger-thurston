import PrefixFrequenciesSplit
/-!
# The final central kernel is the product of its real frequency pairs

All splittings are explicit and use the same real Fourier orbits for
every member of a tuple. This includes the degree-one initial layer.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Stage
open Smooth Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}

def Last (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) :
    Subgroup (Stage ι H n) where
  carrier := {x | Top n x.jet}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy
    have e := (top_product H.property x.valid y.valid hx).1
    intro a ha
    rw [mul_jet,e,Pi.add_apply,hx a ha,hy a ha,zero_add]
  inv_mem' := by
    intro x hx a ha
    rw [inv_jet,Pi.neg_apply,hx a ha,neg_zero]

lemma last_kernel (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) :
    Last ι H (n+1) = (lower H ι (Nat.le_succ n)).ker := by
  ext x
  exact (ker_top x).symm

lemma last_initial (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) :
    Last ι H 0 = ⊤ := by
  apply top_unique
  intro x _ a ha
  rw [mem_Ico] at ha;omega

def topRadius (H : Radius) (n : ℕ) := ((n+1:ℕ):ℝ)*H.val

lemma topRadius_one (H : Radius) (n : ℕ) : 1 ≤ topRadius H n :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n+1 by omega)) H.property

namespace Last
variable (x y : ↥(Last ι H n))

lemma off (a : ℕ) (ha : a ≠ n+1) : x.val.jet a = 0 := by
  by_cases h : a ∈ Ico 1 (n+2)
  · exact x.property a (mem_Ico.mpr (by rw [mem_Ico] at h;omega))
  · exact x.val.valid.outside a h

lemma cube : Cube (topRadius H n) (x.val.jet (n+1)) :=
  x.val.valid.layer _ (mem_Ico.mpr (by omega))

lemma additive : (x*y).val.jet = x.val.jet + y.val.jet :=
  (top_product H.property x.val.valid y.val.valid x.property).1

lemma central (y : Stage ι H n) : x.val*y = y*x.val := by
  obtain ⟨u,v⟩ := top_product H.property x.val.valid y.valid x.property
  exact Stage.ext (u.trans v.symm)

lemma field_eq (t : ℝ) : field t x.val = t^(n+1) • x.val.jet (n+1) := by
  rw [field,total,Finset.sum_eq_single_of_mem (n+1) (mem_Ico.mpr (by omega))]
  intro a _ ha;rw [off x a ha,smul_zero]

lemma ext (h : x.val.jet (n+1) = y.val.jet (n+1)) : x = y := by
  apply Subtype.ext;apply Stage.ext;funext a
  by_cases ha : a=n+1
  · rwa [ha]
  · rw [off x a ha,off y a ha]

def put (H : Radius) (n : ℕ) (F : ↥(Frequencies.AllFields ι (topRadius H n))) :
    ↥(Last ι H n) := by
  let J : Jet ι := fun a => if a=n+1 then F.val else 0
  have e : Nominal H.val (n+2) J := by
    constructor
    · intro a _
      unfold J;split
      next ha => subst a;exact F.property
      · exact Cube.zero _ _
    · intro a ha
      rw [mem_Ico] at ha
      exact ite_eq_right (by omega)
  refine ⟨⟨J,e⟩,fun a ha => ?_⟩
  rw [mem_Ico] at ha
  exact ite_eq_right (by omega)

lemma put_field (H : Radius) (n : ℕ) (F : ↥(Frequencies.AllFields ι (topRadius H n))) :
    (put H n F).val.jet (n+1) = F.val := ite_eq_left rfl

def unroll (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) :
    ↥(Last ι H n) ≃* Multiplicative ↥(Frequencies.AllFields ι (topRadius H n)) where
  toFun x := Multiplicative.ofAdd ⟨_,cube x⟩
  invFun F := put H n F.toAdd
  left_inv _ := ext _ _ (put_field _ _ _)
  right_inv _ := congrArg Multiplicative.ofAdd (Subtype.ext (put_field _ _ _))
  map_mul' x y := congrArg Multiplicative.ofAdd (Subtype.ext
    (congrFun (additive x y) (n+1)))

def split (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) :
    ↥(Last ι H n) ≃* Multiplicative (Frequencies.Family ι (topRadius H n)) :=
  (unroll ι H n).trans (Frequencies.split ι (zero_le_one.trans (topRadius_one H n))).toMultiplicative

end Last
end HaefligerThurston.Prefix.Graded.Stage
