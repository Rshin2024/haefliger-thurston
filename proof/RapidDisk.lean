import RapidBox
import Mathlib.Topology.Algebra.FilterBasis

/-! The group of diffeomorphisms of one round disk fixing some collar,
extended by the identity. Its topology is the smooth group topology
specified at the identity by uniform bounds on the jets of both maps. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Shifts
open Filter Metric Set Topology
open scoped Pointwise

def disk (r : ℝ) := {x : Plane | x.1^2 + x.2^2 ≤ r}

lemma disk_mono : Monotone disk :=
  fun _ _ e _ hx => (show _ ≤ _ from hx).trans e

lemma Fixes.mono {g : PlaneGroup} {s t : Set Plane} (h : Fixes s g) (e : s ⊆ t) :
    Fixes t g := fun _ hp => h _ (fun q => hp (e q))

def collar : Subgroup PlaneGroup where
  carrier := {g | ∃ r : ℝ, r < 1 ∧ Fixes (disk r) g}
  one_mem' := ⟨0,zero_lt_one,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨r,hr,a⟩ ⟨s,hs,b⟩
    exact ⟨max r s,max_lt hr hs,
      (a.mono (disk_mono (le_max_left _ _))).mul (b.mono (disk_mono (le_max_right _ _)))⟩
  inv_mem' := by
    rintro g ⟨r,hr,h⟩
    exact ⟨r,hr,h.inv⟩

lemma disk_inside {g : PlaneGroup} (h : g ∈ collar) : Inside g.val 1 := by
  obtain ⟨r,hr,h⟩ := h
  apply Fixes.inside
  apply h.mono
  rintro ⟨x,y⟩ hx
  change x^2 + y^2 ≤ r at hx
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg y]⟩)
    (abs_le.mpr ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg x]⟩)

def narrow (m : ℕ) (g : PlaneGroup) :=
  Size (move g) m (tol m) ∧ Size (move g⁻¹) m (tol m)

def disks (m : ℕ) : Set collar := {g | narrow m g.val}

lemma disks_iff (m : ℕ) (x : collar) :
    x ∈ disks m ↔ x.val ∈ PlaneScale.U 1 m :=
  ⟨fun h => ⟨by rw [Nat.cast_one];exact disk_inside x.property,h⟩,fun h => h.2⟩

lemma tol_anti : Antitone tol := by
  intro n m h
  have hn : (n:ℝ) ≤ m := by exact_mod_cast h
  rw [tol,tol,Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul (by linarith) (wt_mono h) (wt_nn _) (by positivity)

lemma disks_anti : Antitone disks := by
  intro n m h u hu
  exact ⟨hu.1.mono h (tol_anti h),hu.2.mono h (tol_anti h)⟩

lemma narrow_eventually {x : ℕ → PlaneGroup} (h : tail x ∈ PlaneScale.K) (m : ℕ) :
    ∀ᶠ i in atTop, narrow m (x i) :=
  ((scale_iff.mp h).1.1.eventual m).and ((scale_iff.mp h).1.2.eventual m)

@[instance_reducible]
def diskBasis : GroupFilterBasis collar where
  sets := range disks
  nonempty := ⟨_,0,rfl⟩
  inter_sets := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨_,⟨max i j,rfl⟩,subset_inter (disks_anti (le_max_left _ _))
      (disks_anti (le_max_right _ _))⟩
  one' := by
    rintro _ ⟨m,rfl⟩
    have e := (Size.one (E:=Plane) m).mono le_rfl (tol_pos m).le
    change narrow m 1
    exact ⟨e,by rw [inv_one];exact e⟩
  mul' := by
    rintro _ ⟨m,rfl⟩
    obtain ⟨n,hn⟩ := PlaneScale.uniform (P:=fun x y => narrow m (x*y))
      (fun x y hx hy => narrow_eventually (x:=x*y) (PlaneScale.K.mul_mem hx hy) m) 1
    refine ⟨_,⟨n,rfl⟩,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hn _ ((disks_iff n x).mp hx) _ ((disks_iff n y).mp hy)
  inv' := by
    rintro _ ⟨m,rfl⟩
    refine ⟨_,⟨m,rfl⟩,fun g hg => ?_⟩
    change narrow m g.val⁻¹
    exact ⟨hg.2,by rw [inv_inv];exact hg.1⟩
  conj' := by
    rintro g _ ⟨m,rfl⟩
    obtain ⟨n,hn⟩ := PlaneScale.uniform (P:=fun x _ => narrow m (g.val*x*g.val⁻¹))
      (fun x _ hx _ => narrow_eventually (x:=fun i => g.val*x i*g.val⁻¹)
        (preserved (E:=Plane) g.val ⟨_,hx⟩) m) 1
    refine ⟨_,⟨n,rfl⟩,fun x hx => ?_⟩
    exact hn _ ((disks_iff n x).mp hx) _ ((disks_iff n x).mp hx)

def SmaleDisk : Prop := @ContractibleSpace collar diskBasis.topology

end HaefligerThurston.Rapid
