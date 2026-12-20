import FiniteCritical.PackSeries

/-!
# Packing compact permutations

The functions used in the two inverse identities are literal series of
displacements. Their permutation laws do not use a limiting argument.
-/

noncomputable section
namespace Critical.Pack
open Set Metric Equiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r i : ℕ} {l R p C : ℝ} {z : E} {f g : ℕ → Perm E}

def disp (f : Perm E) : E → E := (f : E → E) - id

def pieces (z : E) (l : ℝ) (f : ℕ → Perm E) (j : ℕ) : E → E :=
  zoom z (l^j) (disp (f j))

def paste (z : E) (l : ℝ) (f : ℕ → Perm E) (x : E) : E :=
  x + series (pieces z l f) x

theorem pieces_vanish (hl : 0 < l) (z : E)
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x) :
    VanishesOutside (slot z l hl R) (pieces z l f) := by
  intro j x hx
  rw [mem_slot_iff] at hx
  change l^j • (f j ((frame z l hl j).symm x) - (frame z l hl j).symm x) = 0
  rw [hf j _ hx, sub_self, smul_zero]

theorem piece_apply (hl : 0 < l) (z : E) (f : ℕ → Perm E) (i : ℕ) (x : E) :
    frame z l hl i x + pieces z l f i (frame z l hl i x) =
      frame z l hl i (f i x) := by
  change frame z l hl i x + l^i • disp (f i) ((frame z l hl i).symm (frame z l hl i x)) = _
  rw [Equiv.symm_apply_apply,frame_apply,frame_apply]
  change z + l^i • (x-z) + l^i • (f i x - x) = z + l^i • (f i x - z)
  rw [add_assoc, ← smul_add, add_comm (x-z), sub_add_sub_cancel]

theorem paste_on (hl : 0 < l)
    (hD : Pairwise (fun i j => Disjoint (slot z l hl R i) (slot z l hl R j)))
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x)
    (i : ℕ) (x : E) (hx : x ∈ closedBall (0:E) R) :
    paste z l f (frame z l hl i x) = frame z l hl i (f i x) := by
  have hi : frame z l hl i x ∈ slot z l hl R i := ⟨_,hx,rfl⟩
  rw [paste, series_on hD (pieces_vanish hl z hf) hi]
  exact piece_apply hl z f i x

theorem paste_off (hl : 0 < l)
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x)
    (x : E) (hx : x ∉ ⋃ j, slot z l hl R j) : paste z l f x = x := by
  rw [paste, series_off (pieces_vanish hl z hf) hx, add_zero]

theorem paste_left (hl : 0 < l)
    (hD : Pairwise (fun i j => Disjoint (slot z l hl R i) (slot z l hl R j)))
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x)
    (hg : ∀ j x, x ∉ closedBall (0:E) R → g j x = x)
    (h : ∀ j x, g j (f j x) = x) :
    Function.LeftInverse (paste z l g) (paste z l f) := by
  intro x
  by_cases hx : x ∈ ⋃ j, slot z l hl R j
  · obtain ⟨j,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    have hm : f j y ∈ closedBall (0:E) R := by
      by_contra e
      have he := (f j).injective (hf j (f j y) e)
      exact e (he.symm ▸ hy)
    rw [paste_on hl hD hf j y hy, paste_on hl hD hg j _ hm, h j y]
  · rw [paste_off hl hf x hx, paste_off hl hg x hx]

omit [NormedSpace ℝ E] in
theorem inv_off (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x) :
    ∀ j x, x ∉ closedBall (0:E) R → (f j).symm x = x := by
  intro j x hx
  apply (f j).injective
  exact ((f j).apply_symm_apply x).trans (hf j x hx).symm

def perm (z : E) (l R : ℝ) (hl : 0 < l)
    (hD : Pairwise (fun i j => Disjoint (slot z l hl R i) (slot z l hl R j)))
    (f : ℕ → Perm E) (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x) : Perm E where
  toFun := paste z l f
  invFun := paste z l (fun j => (f j).symm)
  left_inv := paste_left hl hD hf (inv_off hf) (fun j x => (f j).symm_apply_apply x)
  right_inv := paste_left hl hD (inv_off hf) hf (fun j x => (f j).apply_symm_apply x)

theorem paste_disp (z : E) (l : ℝ) (f : ℕ → Perm E) :
    paste z l f - id = series (pieces z l f) := by
  funext x
  exact add_sub_cancel_left x _

theorem paste_support (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x) (x : E)
    (hx : x ∉ closedBall z (‖z‖+R)) : paste z l f x = x := by
  apply paste_off hl hf
  intro h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  exact hx (slot_subset hl hl' hR z j hj)

theorem paste_compact [ProperSpace E] (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (z : E) (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x) :
    HasCompactSupport (paste z l f - id) := by
  apply HasCompactSupport.intro (isCompact_closedBall z (‖z‖+R))
  intro x hx
  exact sub_eq_zero.mpr (paste_support hl hl' hR hf x hx)

theorem pieces_contDiff (z : E) (l : ℝ) (hc : ∀ j, ContDiff ℝ r (f j : E → E)) :
    ∀ j, ContDiff ℝ r (pieces z l f j) :=
  fun j => zoom_contDiff ((hc j).sub contDiff_id) z _

theorem pieces_size (hl : 0 < l) (hl' : l ≤ 1) (hr : 1 ≤ r) (hp : 0 ≤ p)
    (hC : 0 ≤ C) (hc : ∀ j, ContDiff ℝ r (f j : E → E))
    (hb : ∀ j, Size r (C*p^j) (disp (f j))) (z : E) :
    ∀ j, Size r (C * (p / l^(r-1))^j) (pieces z l f j) :=
  fun j => zoom_size ((hc j).sub contDiff_id) hl hl' hr hp hC (hb j) z

theorem paste_regular [CompleteSpace E] (hl : 0 < l) (hl' : l ≤ 1) (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : p < l^(r-1)) (hC : 0 ≤ C)
    (hD : Pairwise (fun i j => Disjoint (slot z l hl R i) (slot z l hl R j)))
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x)
    (hc : ∀ j, ContDiff ℝ r (f j : E → E)) (hb : ∀ j, Size r (C*p^j) (disp (f j))) :
    ContDiff ℝ r (paste z l f) ∧ Size r C (paste z l f - id) := by
  have hq0 : 0 ≤ p/l^(r-1) := by positivity
  have hq1 : p/l^(r-1) < 1 := (div_lt_one (pow_pos hl _)).mpr hq
  have c := pieces_contDiff z l hc
  have b := pieces_size hl hl' hr hp hC hc hb z
  refine ⟨contDiff_id.add (series_contDiff hq0 hq1 c b),?_⟩
  rw [paste_disp]
  exact series_size hq0 hq1 hC c b hD (closed_slot hl z R) (pieces_vanish hl z hf)

theorem exists_pack [ProperSpace E] (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖ + R) < ‖z‖ - R) (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : p < l^(r-1)) (hC : 0 ≤ C)
    (hf : ∀ j x, x ∉ closedBall (0:E) R → f j x = x)
    (hc : ∀ j, ContDiff ℝ r (f j : E → E)) (hb : ∀ j, Size r (C*p^j) (disp (f j))) :
    ∃ U : Perm E,
      (∀ j x, x ∈ closedBall (0:E) R → U (frame z l hl j x) = frame z l hl j (f j x)) ∧
      (∀ x, x ∉ ⋃ j, slot z l hl R j → U x = x) ∧
      ContDiff ℝ r (U : E → E) ∧ HasCompactSupport (disp U) ∧ Size r C (disp U) := by
  have hD := slots_disjoint hl hl' hR hs
  have h := paste_regular hl hl' hr hp hq hC hD hf hc hb
  exact ⟨perm z l R hl hD f hf, paste_on hl hD hf, paste_off hl hf,
    h.1, paste_compact hl hl' hR z hf, h.2⟩

end Critical.Pack
