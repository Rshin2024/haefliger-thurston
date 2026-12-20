import FiniteDirect.AffinePlotVary

/-!
# Genuine affine realizations of small bar triangles and tetrahedra

We prove all four face equalities in the based plot model. The final
face uses constant right translation by the inverse of the last
inhomogeneous entry.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

def affine (v : Fin (n+1) → Diff E) : Plot E n := by
  classical
  exact if h : SmallVertices v then
    Plot.normalize _ (affine_family h).choose_spec.1 else Plot.constant

lemma affine_action {v : Fin (n+1) → Diff E} (h : SmallVertices v) (hl : v (Fin.last n) = 1)
    (t : Point n) (x : E) : (affine v).val t • x = mix (fun i => v i • x) t.val := by
  classical
  let F := (affine_family h).choose
  have he : F (last n) = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro y
    change (affine_family h).choose (corner (Fin.last n)) • y = _
    rw [(affine_family h).choose_spec.2,mix_corner,hl]
  rw [affine,dite_eq_left h]
  change (F t * (F (last n))⁻¹) • x = _
  rw [he,inv_one,mul_one]
  exact (affine_family h).choose_spec.2 _ _

lemma affine_corner {v : Fin (n+1) → Diff E} (h : SmallVertices v) (hl : v (Fin.last n) = 1)
    (j : Fin (n+1)) : (affine v).val (corner j) = v j := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro x
  rw [affine_action h hl,mix_corner]

lemma affine_face {v : Fin (n+2) → Diff E} {w : Fin (n+1) → Diff E}
    (h : SmallVertices v) (hl : v (Fin.last (n+1)) = 1)
    (k : SmallVertices w) (kl : w (Fin.last n) = 1)
    (i : Fin (n+2)) (g : Diff E) (he : ∀ j, v (i.succAbove j) = w j * g) :
    (affine v).face i = affine w := by
  apply Plot.ext_smul
  intro t x
  rw [Plot.face,Plot.pull_apply,mul_smul,facePoints,affine_corner h hl,he,kl,one_mul,
    affine_action h hl,affine_action k kl,mix_bary]
  apply congrArg (fun z : Fin (n+1) → E => mix z t.val)
  funext j
  rw [facePoints,mix_corner,he,mul_smul,smul_inv_smul]

def vertices₂ (x y : Diff E) : Fin 3 → Diff E := ![x*y,y,1]
def vertices₃ (x y z : Diff E) : Fin 4 → Diff E := ![x*y*z,y*z,z,1]
def bar₂ (x y : Diff E) := affine (vertices₂ x y)
def bar₃ (x y z : Diff E) := affine (vertices₃ x y z)

def small (x : Diff E) := gauge x 1 ≤ 1/100

omit [FiniteDimensional ℝ E] in
lemma small_le {x : Diff E} (h : small x) : gauge x 1 ≤ 1/4 := h.trans (by norm_num)

lemma gauge_mul {x y : Diff E} {a b : ℝ} (hx : gauge x 1 ≤ a) (hy : gauge y 1 ≤ b) :
    gauge (x*y) 1 ≤ a*(b+1)+b := by
  have h := ((gauge_size x 1).mono le_rfl hx).mul ((gauge_size y 1).mono le_rfl hy)
  simpa using gauge_le h

variable {x y z : Diff E}

lemma small_product (hx : small x) (hy : small y) : gauge (x*y) 1 ≤ 1/40 :=
  (gauge_mul hx hy).trans (by norm_num)

lemma small_triple (hx : small x) (hy : small y) (hz : small z) :
    gauge (x*y*z) 1 ≤ 1/4 :=
  (gauge_mul (small_product hx hy) hz).trans (by norm_num)

lemma vertices₂_small (hxy : gauge (x*y) 1 ≤ 1/4) (hy : gauge y 1 ≤ 1/4) :
    SmallVertices (vertices₂ x y) := by
  intro j
  fin_cases j
  · exact hxy
  · exact hy
  · change gauge (1:Diff E) 1 ≤ 1/4
    rw [gauge_one]; norm_num

lemma pair_small (hx : small x) (hy : small y) : SmallVertices (vertices₂ x y) :=
  vertices₂_small ((small_product hx hy).trans (by norm_num)) (small_le hy)

lemma triple_small (hx : small x) (hy : small y) (hz : small z) :
    SmallVertices (vertices₃ x y z) := by
  intro j
  fin_cases j
  · exact small_triple hx hy hz
  · exact (small_product hy hz).trans (by norm_num)
  · exact small_le hz
  · change gauge (1:Diff E) 1 ≤ 1/4
    rw [gauge_one]; norm_num

theorem face_zero (hx : small x) (hy : small y) (hz : small z) :
    (bar₃ x y z).face 0 = bar₂ y z := by
  apply affine_face (triple_small hx hy hz) rfl (pair_small hy hz) rfl _ 1
  intro j
  rw [mul_one]
  fin_cases j <;> rfl

theorem face_one (hx : small x) (hy : small y) (hz : small z) :
    (bar₃ x y z).face 1 = bar₂ (x*y) z := by
  apply affine_face (triple_small hx hy hz) rfl
    (vertices₂_small (small_triple hx hy hz) (small_le hz)) rfl _ 1
  intro j
  rw [mul_one]
  fin_cases j <;> rfl

theorem face_two (hx : small x) (hy : small y) (hz : small z) :
    (bar₃ x y z).face 2 = bar₂ x (y*z) := by
  have h : gauge (x*(y*z)) 1 ≤ 1/4 := by rw [← mul_assoc]; exact small_triple hx hy hz
  apply affine_face (triple_small hx hy hz) rfl
    (vertices₂_small h ((small_product hy hz).trans (by norm_num))) rfl _ 1
  intro j
  rw [mul_one]
  fin_cases j
  · exact mul_assoc x y z
  · rfl
  · rfl

theorem face_three (hx : small x) (hy : small y) (hz : small z) :
    (bar₃ x y z).face 3 = bar₂ x y := by
  apply affine_face (triple_small hx hy hz) rfl (pair_small hx hy) rfl _ z
  intro j
  fin_cases j
  · rfl
  · rfl
  · exact (one_mul z).symm

theorem bar₃_action (hx : small x) (hy : small y) (hz : small z) (t : Point 3) (v : E) :
    (bar₃ x y z).val t • v = ∑ i, t.val i • (vertices₃ x y z i • v) := by
  rw [bar₃,affine_action (triple_small hx hy hz) rfl,mix_apply]

theorem bar₂_action (hx : small x) (hy : small y) (t : Point 2) (v : E) :
    (bar₂ x y).val t • v = ∑ i, t.val i • (vertices₂ x y i • v) := by
  rw [bar₂,affine_action (pair_small hx hy) rfl,mix_apply]

end FiniteOrderTools.AffinePlot
