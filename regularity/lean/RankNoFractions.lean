import RankTrace

/-! The no-fractions rank calculation from the full matrices of
operators to exactness, with a polynomial realization for each cycle. -/
noncomputable section
namespace HaefligerThurston.Rank.Weyl
open Module Matrix MvPolynomial HaefligerThurston.Interpolation

variable {M A R J : Type} [AddCommGroup M] [Module ℝ M] [CommRing A]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] {r : ℕ}
    (W : Weyl R J A M) (p : Pivot R J r)

abbrev Lower (p : Pivot R J r) := Other p.row

def combined (X : Matrix (Lower p) (Lower p) ℝ) (a : ℕ) : End ℝ M :=
  ∑ i, ∑ j, X i j • W.actionFamily p (i,j,a)

lemma combined_character (X : Matrix (Lower p) (Lower p) ℝ) (a : ℕ) :
    WordPair (W.actionFamily p) (character p) (W.combined p X a) ((r:ℝ)*X.trace) := by
  have eq : ∑ i, ∑ j, X i j * character p (i,j,a) = (r:ℝ)*X.trace := by
    simp [character,Matrix.trace,mul_ite, ←Finset.sum_mul,mul_comm]
  rw [←eq]
  exact WordPair.sum _ fun i _ => WordPair.sum _ fun j _ =>
    WordPair.scale (X i j) (WordPair.gen (i,j,a))

structure Model (z : M) where
  U : Type
  n : Type
  V : Type
  [jfin : Fintype U]
  [jde : DecidableEq U]
  [nfin : Fintype n]
  [nde : DecidableEq n]
  [vadd : AddCommGroup V]
  [vmod : Module ℝ V]
  g : Slots U (Lower p) n
  commute : ∀ i j : Option U, i ≠ j → ∀ x y, Commute (g i x) (g j y)
  lie : ∀ i x y, g i (x*y-y*x) = g i x * g i y - g i y * g i x
  transpose : ∀ i x, g i xᵀ = (g i x)ᵀ
  fixed : ∀ s : Finset U, Anchored (fun x => g none x + block (family g) s x)
  moving : ∀ s : Finset U, MovingTensors (block (family g) s)
  embed : M →ₗ[ℝ] V
  evaluate : Matrix n n (MvPolynomial U ℝ) →ₗ[ℝ] V
  initial : embed z = evaluate 1
  kernel : ∀ v, embed v = 0 → v ∈ discarded (W.C p)
  compatible : ∀ X a v T, embed v = evaluate T →
       embed (W.combined p X a v) = evaluate (current (family g) X a * T)

attribute [local instance] Model.jfin Model.jde Model.nfin Model.nde Model.vadd Model.vmod


theorem separate {z : M} (D : W.Model p z) :
    ∃ u, WordPair (W.actionFamily p) (character p) u 1 ∧ u z ∈ discarded (W.C p) := by
  have sep := tensor_interpolation D.g (r:ℝ) (Nat.cast_nonneg _)
    D.commute D.lie D.transpose D.fixed D.moving
  let S := simulation (W.actionFamily p) (character p) D.embed D.evaluate
  have hc : ContainsCurrents S (lifted (family D.g)) (fun X => (r:ℝ)*X.trace) :=
    fun X a => ⟨W.combined p X a,W.combined_character p X a,D.compatible X a⟩
  obtain ⟨u,hw,ha⟩ := sep S hc
  refine ⟨u,hw,D.kernel _ ?_⟩
  have he := ha z 1 D.initial
  simpa only [zero_mul,map_zero] using he

/-- Maximal-minor selection and the trace obstruction are conclusions.
No dimension or rank outside the mixed tensor bounds on Model is assumed. -/
theorem exact_of_models (models : ∀ (s : ℕ) (q : Pivot R J s), ∀ z ∈ W.Z,
    Nonempty (W.Model q z)) : W.Z ≤ W.B := by
  by_contra hn
  obtain ⟨s,q,v,hv,out,h⟩ := W.force hn
  obtain ⟨D⟩ := models s q v hv
  obtain ⟨u,word,kill⟩ := W.separate q D
  have hx := (word.eigen (K:=W.K q) (fun t => W.keep_theta q t.1 t.2.1 t.2.2) h).2
  rw [one_smul] at hx
  exact out (((W.K q).sub_mem_iff_right (W.coord_included q kill)).mp hx)
end HaefligerThurston.Rank.Weyl
