import FactorRealRegion

/-!
# The finite derivative induction for the actual auxiliary transports

All constants depend only on the atlas, finite order and fixed input
bound. The transport is the true nonlinear map Q⁻¹ ∘ A⁻¹ ∘ Φ.
The pointwise recurrence uses derivatives of T strictly below the
current order and gives a linear estimate in the source jet size.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  {q r : ℕ} {M U E : ℝ}

/-- Uniform operator bounds for both cutoffs on every patch. -/
def Pieces (a : Atlas (Space I)) (q : ℕ) (g : Space I → Space I) (U E : ℝ) :=
  ∀ (i : Fin a.m) (j : ℕ), j ≤ q → ∀ x,
    ‖iteratedFDeriv ℝ j (a.ψ i.val • g) x‖ ≤ U*E ∧
    ‖iteratedFDeriv ℝ j (a.ρ i • g) x‖ ≤ U*E

lemma pieces_exist (a : Atlas (Space I)) (q : ℕ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g →
      ∀ E, 0 ≤ E → SmallJet q g E → Pieces a q g U E := by
  choose c _ hc using fun i : Fin a.m => low_cutoff (a.ψ_contDiff i.val) (a.ψ_compact i.val) q
  choose d _ hd using fun i : Fin a.m => low_cutoff (a.smooth i) (a.rho_compact i) q
  obtain ⟨U,hU⟩ := Finite.exists_le (fun i => max (c i) (d i))
  refine ⟨max 1 U,le_max_left _ _,?_⟩
  intro g hg E he h i j hj x
  have hv := (hU i).trans (le_max_right (1:ℝ) U)
  exact ⟨(hc i g hg E he h j hj x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hv) he),
    (hd i g hg E he h j hj x).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hv) he)⟩

def finiteError (I : Type*) [Fintype I] (r : ℕ) (M U : ℝ) :=
  Real.sqrt (Fintype.card (Fin r → I)) * lowCost r M U

def finiteCost (a : Atlas (Space I)) (r : ℕ) (M U : ℝ) :=
  (10*3^a.m) * (2^a.m * a.m * 4 * finiteError I r M U + M^r * a.m)

omit [DecidableEq I] in
lemma finiteCost_nn (a : Atlas (Space I)) (r : ℕ) (hm : 0 ≤ M) (hu : 0 ≤ U) :
    0 ≤ finiteCost a r M U := by
  unfold finiteCost finiteError lowCost
  positivity

variable (b : Data a δ η ε g)

lemma finite_errors (hr : 1 < r) (hq : r ≤ q) (hm : 1 ≤ M) (hu : 0 ≤ U) (he : 0 ≤ E)
    (h : SmallJet q g E) (hp : Pieces a q g U E) (ht : ∀ i, Bdd (⇑(b.T i)) r M)
    (i : Fin a.m) (x : Space I) :
    ‖b.impArray r i x‖ ≤ finiteError I r M U * E ∧
    ‖b.expArray r i x‖ ≤ finiteError I r M U * E := by
  have h' : SmallJet r g E := fun j hj => h j (hj.trans hq)
  have hρ (z : Space I) : |a.ρ i z| ≤ 1 := by
    rw [abs_of_nonneg (a.nonneg i z)]
    exact (Finset.single_le_sum (f := fun j => a.ρ j z) (fun j _ => a.nonneg j z)
      (Finset.mem_univ i)).trans (a.total z)
  rw [b.imp_exact hr,b.exp_exact,finiteError,mul_assoc]
  exact ⟨low_combined hr b.smooth (a.ψ_contDiff _) (b.T_smooth i).1 hm hu he
      (ht i) (a.ψ_bounds _) h' (fun j hj y => (hp i j (hj.trans hq) y).1) x,
    low_combined hr b.smooth (a.smooth _) (b.T_smooth i).1 hm hu he
      (ht i) hρ h' (fun j hj y => (hp i j (hj.trans hq) y).2) x⟩

lemma finite_point (hr : 1 < r) (hq : r ≤ q) (hm : 1 ≤ M) (hu : 0 ≤ U) (he : 0 ≤ E)
    (hε : ε ≤ 1/4) (h : SmallJet q g E) (hp : Pieces a q g U E)
    (ht : ∀ i, Bdd (⇑(b.T i)) r M) (i : Fin a.m) (x : Space I) :
    ‖components I (b.T i) r x‖ ≤ finiteCost a r M U * E := by
  have hM := zero_le_one.trans hm
  have hd (j : Fin a.m) (z : Space I) : ‖fderiv ℝ (b.T j) z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one] using ht j 1 le_rfl hr z
  let F := finiteError I r M U
  have hlo : b.lower r x ≤ 2^a.m * a.m * 4 * F * E := by
    have hsum (j : Fin a.m) :
        2 * (‖b.impArray r j x‖ + ‖b.expArray r j x‖) ≤ 4*F*E := by
      obtain ⟨h₁,h₂⟩ := b.finite_errors hr hq hm hu he h hp ht j x
      unfold F; linarith only [h₁,h₂]
    apply (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsum j)) (by positivity : (0:ℝ) ≤ 2^a.m)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hsum : b.directSum r x ≤ (a.m:ℝ) * E := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h r hq (b.T j x))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (b.auxiliary_pointwise hr hε hM hd i x).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add hlo (mul_le_mul_of_nonneg_left hsum (pow_nonneg hM r)))
    (by positivity : (0:ℝ) ≤ 10*3^a.m)).trans
  unfold finiteCost F
  exact le_of_eq (by ring)

def finiteLimit (a : Atlas (Space I)) (U : ℝ) : ℕ → ℝ
  | 0 => a.speed
  | j+1 => max (finiteLimit a U j) (finiteCost a (j+1) (finiteLimit a U j) U)

omit [DecidableEq I] in
lemma speed_limit (a : Atlas (Space I)) (U : ℝ) (j : ℕ) : a.speed ≤ finiteLimit a U j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_max_left _ _)

lemma finite_transport (hu : 0 ≤ U) (he : 0 ≤ E) (he' : E ≤ 1) (hε : ε ≤ 1/4)
    (h : SmallJet q g E) (hp : Pieces a q g U E) (r : ℕ) (hr : r ≤ q) :
    ∀ i, Bdd (⇑(b.T i)) (r+1) (finiteLimit a U r) := by
  induction r with
  | zero => intro i j hj hj'; omega
  | succ r ih =>
    intro i j hj hj' x
    have hprev := ih (by omega)
    by_cases hlt : j < r+1
    · exact (hprev i j hj hlt x).trans (le_max_left _ _)
    have eq : j = r+1 := by omega
    subst j
    by_cases hz : r = 0
    · subst r
      rw [norm_iteratedFDeriv_one]
      exact (b.uniform_speed i x).trans (speed_limit a U _)
    have hm := a.speed_ge.trans (speed_limit a U r)
    apply (array_to_op (b.T_smooth i).1 _ x).trans
    apply (b.finite_point (by omega : 1 < r+1) hr hm hu he hε h hp hprev i x).trans
    exact (mul_le_of_le_one_right (finiteCost_nn _ _ (zero_le_one.trans hm) hu) he').trans
      (le_max_right _ _)

lemma finite_array (hu : 0 ≤ U) (he : 0 ≤ E) (he' : E ≤ 1) (hε : ε ≤ 1/4)
    (h : SmallJet q g E) (hp : Pieces a q g U E) (hr : 2 ≤ r) (hq : r ≤ q)
    (i : Fin a.m) (x : Space I) :
    ‖components I (b.T i) r x‖ ≤ finiteCost a r (finiteLimit a U q) U * E := by
  have ht := b.finite_transport hu he he' hε h hp q le_rfl
  exact b.finite_point hr hq (a.speed_ge.trans (speed_limit a U q)) hu he hε h hp
    (fun j k hk hk' => ht j k hk (by omega)) i x

end HaefligerThurston.Factor.Geometry.Data
