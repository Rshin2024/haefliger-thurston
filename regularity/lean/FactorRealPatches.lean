import FactorRealWord

/-!
# Concrete correction word in diffeomorphisms supported on radius three

The actual factors telescope to Q_m and the actual conjugated factors
telescope to Φ_m. The comparison uses faithful point actions.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open List Metric MeasureTheory Coordinates Concrete Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}

namespace Atlas.Extensions

variable {u : Fin a.m → Space I → Space I} {A : Fin a.m → Space I ≃ₜ Space I}
  (e : a.Extensions δ u A)

def disks (i : Fin a.m) : Disk (Space I) :=
  fromHomeo (A i) (e.smooth i).1 (e.smooth i).2 (fun x hx => e.inside i x hx.le)

omit [DecidableEq I] in
lemma disks_apply (i : Fin a.m) (x : Space I) : e.disks i • x = A i x := rfl

omit [DecidableEq I] in
lemma disks_displacement (i : Fin a.m) : displacement (e.disks i) = δ • u i := by
  funext x
  rw [displacement_apply,e.disks_apply,e.value,add_sub_cancel_left,Pi.smul_apply]

end Atlas.Extensions

namespace Data

variable (b : Data a δ η ε g)

def qDisk (j : Fin (a.m+1)) : Disk (Space I) := by
  refine fromHomeo (b.Q j) (b.Qs j).1 (b.Qs j).2 ?_
  intro x hx
  rw [b.value,b.g_radius_two x (by linarith),smul_zero,add_zero]

def phiDisk (j : Fin (a.m+1)) : Disk (Space I) :=
  fromHomeo (b.Φ j) (b.product_smooth j).1 (b.product_smooth j).2
    (fun x hx => b.product_support _ x (by linarith [b.δpos]))

def part (i : Fin a.m) : Disk (Space I) :=
  b.qDisk i.succ * (b.qDisk i.castSucc)⁻¹

def entry (L : Fin a.m → Disk (Space I)) (i : Fin a.m) := (L i,b.part i)
def patches (L : Fin a.m → Disk (Space I)) := List.ofFn (b.entry L)

def Fits (L : Fin a.m → Disk (Space I)) := ∀ i x, L i • x = b.A i x

variable {L : Fin a.m → Disk (Space I)}

omit [DecidableEq I] in
lemma fits_extensions {u : Fin a.m → Space I → Space I} {A : Fin a.m → Space I ≃ₜ Space I}
    (e : a.Extensions δ u A) (h : b.A = A) : b.Fits e.disks := by
  intro i x
  rw [h,e.disks_apply]

omit [DecidableEq I] in
lemma partial_zero : b.qDisk 0 = 1 := by
  apply disk_ext
  intro x
  rw [one_smul]
  exact (b.endpoints x).1

omit [DecidableEq I] in
lemma product_zero : b.phiDisk 0 = 1 := by
  apply disk_ext
  intro x
  rw [one_smul]
  rfl

omit [DecidableEq I] in
lemma part_step (i : Fin a.m) : b.part i * b.qDisk i.castSucc = b.qDisk i.succ := by
  rw [part,inv_mul_cancel_right]

omit [DecidableEq I] in
lemma part_smul (i : Fin a.m) (x : Space I) : b.part i • x = b.G i x := rfl

omit [DecidableEq I] in
lemma part_conj (h : b.Fits L) (i : Fin a.m) (x : Space I) :
    (L i * b.part i * (L i)⁻¹) • x = b.fragment i x := by
  have hi : (L i)⁻¹ • x = (b.A i).symm x := by
    apply MulAction.injective (L i)
    dsimp only
    rw [smul_inv_smul,h,Homeomorph.apply_symm_apply]
  rw [mul_smul,mul_smul,hi,b.part_smul,h]
  rfl

omit [DecidableEq I] in
lemma product_step (h : b.Fits L) (i : Fin a.m) :
    (L i * b.part i * (L i)⁻¹) * b.phiDisk i.castSucc = b.phiDisk i.succ := by
  apply disk_ext
  intro x
  rw [mul_smul,b.part_conj h]
  change b.fragment i (b.Φ i.val x) = b.Φ (i.val+1) x
  rw [b.step,Homeomorph.trans_apply]

omit [DecidableEq I] in
lemma patches_first (L : Fin a.m → Disk (Space I)) :
    (b.patches L).map Prod.fst = List.ofFn L := by
  rw [patches,map_ofFn]
  rfl

omit [DecidableEq I] in
lemma patches_fragments (L : Fin a.m → Disk (Space I)) :
    fragments (b.patches L) = b.qDisk (Fin.last a.m) := by
  have h := fragments_drop (b.entry L) b.qDisk b.part_step 0
  rw [b.partial_zero,mul_one,Fin.val_zero,drop_zero] at h
  exact h

omit [DecidableEq I] in
lemma patches_expanded (h : b.Fits L) :
    expanded (b.patches L) = b.phiDisk (Fin.last a.m) := by
  have he := expanded_drop (b.entry L) b.phiDisk (b.product_step h) 0
  rw [b.product_zero,mul_one,Fin.val_zero,drop_zero] at he
  exact he

omit [DecidableEq I] in
lemma fragments_apply (L : Fin a.m → Disk (Space I)) (x : Space I) :
    fragments (b.patches L) • x = x + g x := by
  rw [b.patches_fragments]
  exact (b.endpoints x).2

omit [DecidableEq I] in
lemma expanded_apply (h : b.Fits L) (x : Space I) :
    expanded (b.patches L) • x = b.Φ a.m x := by
  rw [b.patches_expanded h]
  rfl

omit [DecidableEq I] in
lemma split_rep (L : Fin a.m → Disk (Space I)) {f : Space I → Space I}
    {l : List (Disk (Space I) × Disk (Space I))}
    (h : ∀ x, x + f x = word l • (x + g x)) :
    rep f = word l * fragments (b.patches L) := by
  apply rep_eq
  intro x
  rw [mul_smul,b.fragments_apply,h]

omit [DecidableEq I] in
lemma iterate_rep (h : b.Fits L) (Y : Disk (Space I)) :
    rep (b.corrected (displacement Y)) = Y * expanded (b.patches L) := by
  apply rep_eq
  intro x
  rw [mul_smul,b.expanded_apply h,b.corrected_value,displacement_apply]
  abel

omit [DecidableEq I] in
/-- The correction scheme now recovers the actual target as soon as
the residual identity and fixed-point equation hold. -/
theorem correction_word (h : b.Fits L) (Y : Disk (Space I))
    {l : List (Disk (Space I) × Disk (Space I))}
    (hf : ∀ x, x + b.corrected (displacement Y) x = word l • (x + g x)) :
    word (l ++ correction (b.patches L)) = Y :=
  recover (b.split_rep L hf) (b.iterate_rep h Y)

end Data
end HaefligerThurston.Factor.Geometry
