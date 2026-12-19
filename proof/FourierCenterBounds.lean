import FourierCenterTest
/-!
# Price of changing the base reference and of a centered rectangle

Only differences of reference values enter these estimates. The
individual reference and the zero-evaluated section can be large.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N : ℕ}
  {t h R B : ℝ} {S : Set (Space ι)}

def baseCost (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) (R : ℝ) :=
  R + 2*((n+1+2:ℕ):ℝ)*overhead ι H.val R (n+1+2)
def sectionCost (n : ℕ) (R : ℝ) := (1+2*((n+2:ℕ):ℝ))*R
def centerCost (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) (R : ℝ) :=
  R + sectionCost n (baseCost ι H n R)

lemma base_ge (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) (hr : 0≤R) :
    R ≤ baseCost ι H n R := by
  have h := overhead_nn ι (zero_le_one.trans H.property) hr (n+1+2)
  exact le_add_of_nonneg_right (by positivity)

lemma section_ge (n : ℕ) (hr : 0≤R) : R ≤ sectionCost n R :=
  le_mul_of_one_le_left hr (le_add_of_nonneg_right (by positivity))

lemma center_ge (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) (hr : 0≤R) :
    R ≤ centerCost ι H n R := by
  have he := hr.trans (base_ge ι H n hr)
  exact le_add_of_nonneg_right (he.trans (section_ge n he))

def Grouped (N : ℕ) (t h R : ℝ) (S : Set (Space ι)) (A : Set (F ι H m)) :=
  ∀ x ∈ A, ∀ y ∈ A, Vertex N t h R S x y

variable {x y z : High ι H n} {u v w : Low ι H n}

omit [DecidableEq ι] in
lemma Vertex.mono {x y : F ι H m} (ht : 0≤t) (e : R≤B) (a : Vertex N t h R S x y) :
    Vertex N t h B S x y := ⟨a.1,a.2.1,a.2.2.enlarge ht e⟩

lemma project_pair (ht : 0≤t) (hu : t≤1) (hr : 0≤R) (a : Vertex N t h R S x y) :
    Vertex N t h (baseCost ι H n R) S (lower ι H n x) (lower ι H n y) :=
  ⟨fun v hv => (a.1 v hv).lower (Nat.le_succ n),
    fun v hv => (a.2.1 v hv).lower (Nat.le_succ n),
    a.2.2.lower (Nat.le_succ n) ht hu hr⟩

lemma section_pair (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (a : Vertex N t h R S u v) (c : Vertex N t h R S u w) :
    Vertex N t h (sectionCost n R) S (Stage.corrected t u v) (Stage.corrected t u w) :=
  ⟨fun f hf => Stage.corrected_fixed (a.1 f hf) (a.2.1 f hf) t,
    fun f hf => Stage.corrected_fixed (c.1 f hf) (c.2.1 f hf) t,
    a.2.2.correct c.2.2 ht hr hh hn⟩

lemma variation (b : Layer ι H m) (ht : 0<t) {z w : b.space}
    (he : Near (t^(m+2)*R) (Stage.field t (inject b z)) (Stage.field t (inject b w)))
    (i : ι) (k : ι → ℤ) :
    ‖modes (top b z) i k - modes (top b w) i k‖ ≤ t*R := by
  have h : Small (t*R) (top b z-top b w) := by
    intro p
    have e := he p
    rw [inject_apply,inject_apply,Stage.Last.field_eq,Stage.Last.field_eq,
      Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _),
      pow_succ t (m+1),mul_assoc] at e
    exact le_of_mul_le_mul_left e (pow_pos ht _)
  rw [←modes_sub (top_cube b z).smooth.continuous (top_cube b w).smooth.continuous]
  exact modes_bound h i k

variable (b : UpperBlock ι H n)

lemma offset_bound (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (a : Vertex N t h R S u v) :
    NearTop b N t h (sectionCost n R) S (offset b t u v) (offset b t u v) := by
  have hs := section_pair ht hr hh hn a a
  have ha : n+2 ∈ Ico 1 (n+1+2) := mem_Ico.mpr (by omega)
  have he : top b (offset b t u v) = (Stage.corrected t u v).jet (n+2) :=
    (offset_top b t u v).trans (ite_eq_left rfl).symm
  rw [NearTop,he]
  exact Label.diagonal ht.le (hr.trans (section_ge _ hr))
    (fun f hf => hs.1 f hf _ ha) (fun i => hs.2.2.left i _ ha)

lemma centered_vertex (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (a : Vertex N t h R S x y) :
    NearTop b N t h (centerCost ι H n R) S (adjusted b t x (lower ι H n y))
      (adjusted b t x (lower ι H n y)) := by
  have h₀ := project_pair ht.le hu hr a
  have hc := offset_bound b ht (hr.trans (base_ge ι H n hr)) hh hn h₀
  have ha : n+2 ∈ Ico 1 (n+1+2) := mem_Ico.mpr (by omega)
  have hx := (x.valid.regular (n+2)).smooth.continuous
  have he := (top_cube b (offset b t (lower ι H n x) (lower ι H n y))).smooth.continuous
  have h₁ : Label N (n+2) t H.val h R S (x.jet (n+2)) (x.jet (n+2)) :=
    Label.diagonal ht.le hr (fun f hf => a.1 f hf _ ha) (fun i => a.2.2.left i _ ha)
  have e : top b (adjusted b t x (lower ι H n y)) =
      x.jet (n+2) + top b (offset b t (lower ι H n x) (lower ι H n y)) := by
    unfold top;rw [adjusted_top,offset_top]
  rw [NearTop,e]
  exact h₁.add hc hx hx he he

lemma centered_pair (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (a : Vertex N t h R S x y) (c : Vertex N t h R S z y) (e : Vertex N t h R S x z) :
    NearTop b N t h (centerCost ι H n R) S (adjusted b t x (lower ι H n y))
      (adjusted b t z (lower ι H n y)) := by
  have hx := centered_vertex b ht hu hr hh hn a
  have hz := centered_vertex b ht hu hr hh hn c
  refine ⟨hx.left,hz.left,hx.size.1,hz.size.1,variation b ht ?_⟩
  rw [field_adjusted b ht,field_adjusted b ht]
  intro p
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
  exact (e.2.2.near p).trans (mul_le_mul_of_nonneg_left (center_ge _ _ _ hr) (pow_nonneg ht.le _))

end HaefligerThurston.Fourier.Center
