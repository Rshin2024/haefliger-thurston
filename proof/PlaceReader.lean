import PlaceRepair

/-!
# A single assembly chain map across all auxiliary compact support bounds

Every fitting simplex has some bound. Independence of the compact
cutoff implies compatibility even when a face is assigned a different
bound. The extension away from fitting generators is irrelevant.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {B : Plan I S} {n m p : ℕ} {K L : ℝ} {N : Model}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma resident_exists {σ : Simplex a ℝ (D × P) n} (h : Fits B.radius σ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ τ : Resident B a D P K n, τ.family = σ := by
  obtain ⟨w,hw⟩ := σ.property
  obtain ⟨R,hr,hR⟩ := hw.supports
  refine ⟨max R 1,le_max_right ..,⟨σ,?_⟩,rfl⟩
  intro i t z hz
  obtain ⟨b,_,hb,hb'⟩ := h i
  by_cases hx : z ∈ strip (D × P) b
  · apply hR i t
    intro he
    apply hz
    exact ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact le_trans hx hb.le),
      closedBall_subset_closedBall (le_max_left ..) he.2⟩
  · exact hb' t z hx

structure Reader (B : Plan I S) (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (N : Model) where
  read : ∀ {K n}, 1 ≤ K → Resident B a D P K n → N.obj n
  equal : ∀ {K L n} (hk : 1 ≤ K) (hl : 1 ≤ L)
    (σ : Resident B a D P K n) (τ : Resident B a D P L n), σ.family = τ.family →
      read hk σ = read hl τ
  base : ∀ {K n} (hk : 1 ≤ K) (σ : Resident B a D P K n),
    σ.family = Simplex.base → read hk σ = N.base n
  pull : ∀ {K n m} (hk : 1 ≤ K) (σ : Resident B a D P K n) (u : Fin (m+1) → Fin (n+1)),
    read hk (σ.pull (corner ∘ u)) = N.pull (read hk σ) u

namespace Reader

variable (R : Reader B a D P N)

open scoped Classical in
def value (x : Simplex a ℝ (D × P) n) : N.obj n :=
  if h : Fits B.radius x then
    R.read (resident_exists h).choose_spec.1 (resident_exists h).choose_spec.2.choose
  else N.base n

lemma value_eq (hK : 1 ≤ K) (σ : Resident B a D P K n) (h : Fits B.radius σ.family) :
    R.value σ.family = R.read hK σ := by
  classical
  rw [value,dite_eq_left h]
  exact R.equal _ _ _ _ (resident_exists h).choose_spec.2.choose_spec

lemma value_base (n : ℕ) : R.value (Simplex.base (n:=n)) = N.base n := by
  classical
  unfold value
  split
  · rename_i h
    exact R.base _ _ (resident_exists h).choose_spec.2.choose_spec
  · rfl

lemma value_pull {σ : Simplex a ℝ (D × P) n} (h : Fits B.radius σ)
    (u : Fin (m+1) → Fin (n+1)) :
    R.value (σ.pull (corner ∘ u)) = N.pull (R.value σ) u := by
  obtain ⟨K,hK,τ,rfl⟩ := resident_exists h
  rw [R.value_eq hK τ h,← R.pull]
  exact R.value_eq hK (τ.pull (corner ∘ u)) (h.pull _)

def linear : (family a ℝ (D × P)).A →+ N.A :=
  Model.extend (M:=family a ℝ (D × P)) (fun _ x => Model.gen (R.value x))

lemma linear_red (x : (family a ℝ (D × P)).obj n) :
    R.linear (Model.red x) = Model.red (R.value x) := by
  rw [Model.red,map_sub,linear,Model.extend_gen,Model.extend_gen]
  exact congrArg (fun t => Model.gen (R.value x) - Model.gen t) (R.value_base n)

def chain : Assembly.ChainMap (region a (D × P) B.radius).C N.complex where
  f := R.linear
  grade _ _ hz := by
    apply map_of_span _ hz
    rintro _ ⟨x,_,rfl⟩
    rw [R.linear_red]
    exact Model.red_mem _
  commute n z hz := by
    cases n with
    | zero =>
      have he : z ∈ (family a ℝ (D × P)).grade 0 := (region a (D × P) B.radius).small _ hz
      rw [Model.grade_zero,AddSubgroup.mem_bot] at he
      rw [he,map_zero,map_zero,map_zero,map_zero]
    | succ n =>
      apply eq_of_span (f:=N.d.comp R.linear)
        (g:=R.linear.comp (family a ℝ (D × P)).d) _ hz
      rintro _ ⟨x,hx,rfl⟩
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,R.linear_red,Model.d_red,
        Model.d_red,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_zsmul,R.linear_red]
      exact congrArg (fun v => (-1:ℤ)^j.val • Model.red v) (R.value_pull hx j.succAbove).symm

def packing (hB : B.Suitable a) (low : Lower a ℝ (D × P) (p+1)) :
    Assembly.Packing (slots a ℝ (D × P)) N.complex (p+1) where
  region := region a (D × P) B.radius
  fits := region_masks _ _ _
  repair := repairable (plan_window hB) _ _
  product := masks_detect low
  pack := R.chain

end Reader
end HaefligerThurston.Placement.Linear
