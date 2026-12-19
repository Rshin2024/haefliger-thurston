import FourierCenterBase
/-!
# Splitting independently of the tuple by the zero-evaluated section

The coordinates are exact bijections of sets for every clock. Only
the assertion that the section evaluates to zero needs t≠0.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ} {t : ℝ}

abbrev lower (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) :
    High ι H n →* Low ι H n := Stage.lower H ι (Nat.le_succ n)

def zeroSection (t : ℝ) (u : Low ι H n) : High ι H n := Stage.corrected t 1 u

lemma lower_zero (t : ℝ) (u : Low ι H n) : lower ι H n (zeroSection t u) = u :=
  Stage.lower_corrected _ _ _

lemma field_one (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) (t : ℝ) :
    Stage.field t (1 : F ι H n) = 0 := by
  simp [Stage.field,total]

lemma field_zero (ht : 0<t) (u : Low ι H n) :
    Stage.field t (zeroSection t u) = 0 := (Stage.agreement ht 1 u).trans (field_one ..)

def difference (t : ℝ) (x : High ι H n) : ↥(Stage.Last ι H (n+1)) := by
  refine ⟨x*(zeroSection t (lower ι H n x))⁻¹,?_⟩
  rw [Stage.last_kernel,MonoidHom.mem_ker]
  change lower ι H n _ = _
  rw [map_mul,map_inv,lower_zero,mul_inv_cancel]

variable (b : UpperBlock ι H n)

lemma lower_inject (z : b.space) : lower ι H n (inject b z) = 1 :=
  (Stage.ker_top _).mpr (inject_last b z)

def first (t : ℝ) (x : High ι H n) := (kernel b).symm (difference t x)

lemma inject_first (t : ℝ) (x : High ι H n) :
    inject b (first b t x) = x*(zeroSection t (lower ι H n x))⁻¹ := by
  rw [inject_apply,first,MulEquiv.apply_symm_apply];rfl

def join (t : ℝ) (z : b.space) (u : Low ι H n) := inject b z * zeroSection t u

lemma lower_join (t : ℝ) (z : b.space) (u : Low ι H n) :
    lower ι H n (join b t z u) = u := by
  rw [join,map_mul,lower_inject,lower_zero,one_mul]

lemma first_join (t : ℝ) (z : b.space) (u : Low ι H n) : first b t (join b t z u) = z := by
  apply inject_injective b
  rw [inject_first,lower_join,join,mul_inv_cancel_right]

def components (t : ℝ) : High ι H n ≃ b.space × Low ι H n where
  toFun x := (first b t x,lower ι H n x)
  invFun p := join b t p.1 p.2
  left_inv x := by dsimp only;rw [join,inject_first,inv_mul_cancel_right]
  right_inv p := by dsimp only;rw [first_join,lower_join]

lemma proj (t : ℝ) (x : High ι H n) : (components b t x).2 = lower ι H n x := rfl

theorem act (t : ℝ) (z : b.space) (x : High ι H n) :
    components b t (inject b z * x) = (z * (components b t x).1,(components b t x).2) := by
  apply Prod.ext
  · change first b t (inject b z * x) = z * first b t x
    apply inject_injective b
    rw [inject_first,map_mul (lower ι H n),lower_inject,one_mul,map_mul,inject_first,mul_assoc]
  · rw [proj,proj,map_mul,lower_inject,one_mul]

def reverse (z : b.space) := (kernel b).symm ((kernel b z)⁻¹)

lemma inject_reverse (z : b.space) : inject b (reverse b z) = (inject b z)⁻¹ := by
  rw [inject_apply,reverse,MulEquiv.apply_symm_apply];rfl

lemma reverse_mul (z : b.space) : reverse b z * z = 1 := by
  apply inject_injective b
  rw [map_mul,inject_reverse,map_one,inv_mul_cancel]

lemma mul_reverse (z : b.space) : z * reverse b z = 1 := by
  apply inject_injective b
  rw [map_mul,inject_reverse,map_one,mul_inv_cancel]

def ref (t : ℝ) (u : Low ι H n) : b.space :=
  (kernel b).symm (Stage.Last.put H (n+1)
    ⟨(t^(n+2))⁻¹ • Stage.field t u,Taylor.scalar_cube (Stage.cube t u) _⟩)

def anti (t : ℝ) (u : Low ι H n) : b.space := reverse b (ref b t u)

lemma rev (t : ℝ) (u : Low ι H n) : anti b t u * ref b t u = 1 :=
  reverse_mul b _

lemma rev' (t : ℝ) (u : Low ι H n) : ref b t u * anti b t u = 1 :=
  mul_reverse b _

lemma ref_top (t : ℝ) (u : Low ι H n) :
    (inject b (ref b t u)).jet (n+2) = (t^(n+2))⁻¹ • Stage.field t u := by
  rw [inject_apply,ref,MulEquiv.apply_symm_apply]
  exact Stage.Last.put_field H (n+1) _

lemma add_jet (z : b.space) (x : High ι H n) :
    (inject b z * x).jet = (inject b z).jet + x.jet :=
  (top_product H.property (inject b z).valid x.valid (inject_last b z)).1

lemma ref_join (t : ℝ) (u v : Low ι H n) :
    join b t (ref b t u) v = Stage.corrected t u v := by
  apply Stage.ext;funext a
  rw [join,add_jet,Pi.add_apply]
  by_cases ha : a=n+2
  · subst a
    rw [ref_top,zeroSection]
    rw [show (Stage.corrected t 1 v).jet (n+2) = Stage.difference t 1 v from ite_eq_left rfl,
      show (Stage.corrected t u v).jet (n+2) = Stage.difference t u v from ite_eq_left rfl]
    rw [Stage.difference,Stage.difference,field_one,zero_sub,smul_neg,smul_sub,sub_eq_add_neg]
  · rw [inject_apply,Stage.Last.off _ a ha,zero_add]
    change (if a=n+2 then Stage.difference t 1 v else v.jet a) =
      (if a=n+2 then Stage.difference t u v else v.jet a)
    rw [ite_eq_right ha,ite_eq_right ha]

lemma ref_first (t : ℝ) (u : Low ι H n) :
    first b t (Stage.pad (Nat.le_succ n) u) = ref b t u := by
  rw [←Stage.anchor t,←ref_join b,first_join]

lemma restored (t : ℝ) (z : b.space) (u v : Low ι H n) :
    join b t (z*ref b t u) v = inject b z * Stage.corrected t u v := by
  rw [←ref_join b,join,join,map_mul,mul_assoc]

end HaefligerThurston.Fourier.Center
