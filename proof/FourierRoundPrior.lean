import FourierRoundData
/-!
# The old local differential is admissible before the first operation
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}

namespace Data
variable (u : Data X F Z g C p L δ) (y : Mix.Guard w₀ U z P D)
    (ha : actors X F ⊆ U) (ht : δ ≤ w₀.t*w₀.R)
include u ha ht

lemma edge (y : Mix.Guard w₀ U z P D) (hi : i∈F) {t : Pin I (Actual ι)}
    (h₀ : t∈(pack (X.row i)).support) (a) (hx : a∈t.2.val) (b) (hy : b∈t.2.val) :
    y.scale.near 0 false a b := by
  have x : Mix.pick a∈U := ha ⟨i,hi,t,h₀,a,hx,rfl⟩
  have z : Mix.pick b∈U := ha ⟨i,hi,t,h₀,b,hy,rfl⟩
  have w := y.start (f:=false) x z ((u.low_actor hi h₀ hx hy).mono ht)
  rwa [u.projects i hi t h₀ a hx,u.projects i hi t h₀ b hy] at w

lemma slot (y : Mix.Guard w₀ U z P D) (hi : i∈F) {t : Pin I (Actual ι)}
    (h₀ : t∈(pack (X.row i)).support) :
    y.scale.slot (Scale.limit (tags F) (fun _ => false) false) h
      (fun _ => false) k false (h i-1) (atomOf t) := by
  have hv := full_mem (full_grade (X.homogeneous i)) h₀
  have hl := List.length_pos_iff.mpr t.2.property.1
  have hq : y.scale.Good k false false {a | a∈t.2.val} :=
    ⟨fun a hx b hy => y.scale.mono (Nat.zero_le _) (u.edge ha ht y hi h₀ a hx b hy),
      fun h => False.elim (by cases h)⟩
  exact ⟨t.1,_,t.2.val.length-1,⟨u.closed i hi t h₀,id⟩,
    ⟨_,hq,_,by omega,fun _ h => h,rfl⟩,by omega,rfl⟩

theorem rows (y : Mix.Guard w₀ U z P D) (w : L≤P.w 0) :
    y.scale.Rows (tags F) h (fun _ => false) X.row p 0 := by
  intro k i _ hi
  have f := u.width i hi
  have hp : pure (Scope.piece (I:=I) (G:=Actual ι)) := fun _ h => h
  have hv : Terms (y.scale.slot (Scale.limit (tags F) (fun _ => false) false) h
      (fun _ => false) k false (h i-1)) (L*1) (X.row i) := by
    apply active_map hp f (AddMonoidHom.id _)
    intro t he _
    exact Terms.single (u.slot ha ht y hi he)
  rw [mul_one] at hv
  exact hv.enlarge (w.trans (P.mono (Nat.zero_le k)))

end Data

omit [DecidableEq ι] in
lemma tariff_width (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Mix.Profile)
    (D M L : ℕ) : L ≤ (Mix.tariff ι n p z D M L).w 0 := by
  rw [Mix.tariff,Mix.price_formula,pow_zero,pow_one]
  exact (by omega : L≤L+2).trans (Nat.le_mul_of_pos_right _ (by positivity))

omit [DecidableEq ι] in
lemma coarse_ready (ok : T.Ready m) (e : t.ε≤θ) (hα : 1≤α) :
    Real.exp (-α*T.T m) ≤ (schedule n ok e (∅:Set (Space ι))).t * Tower.allowance T m θ :=
  (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hα (T.time_pos m).le] :
    -α*T.T m ≤ -T.T m)).trans (le_mul_of_one_le_right (scale_pos _ _).le
      (one_le_two.trans (allowance_two _ _ e)))

end HaefligerThurston.Fourier.Tower.Round
