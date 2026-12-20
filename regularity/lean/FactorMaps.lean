import FactorAtlas

/-!
# Simultaneous smooth localizations and the finite product

All fixed affine extensions are selected before the moving input. The
construction identifies the actual partial products and transport maps.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The displacement derivative bound is ε, and the displacement itself
is bounded by η. Both are uniform over all cumulative maps. -/
structure Data (a : Atlas X) (δ η ε : ℝ) (g : X → X) where
  A : Fin a.m → X ≃ₜ X
  Q : Fin (a.m+1) → X ≃ₜ X
  δpos : 0 < δ
  δsmall : δ ≤ 1/64
  ηpos : 0 ≤ η
  ηsmall : η ≤ δ/8
  εpos : 0 ≤ ε
  εsmall : ε ≤ 1/2
  act : ∀ i x, ‖x‖ ≤ 2 → A i x = expand δ (a.p i) x
  As : ∀ i, ContDiff ℝ ∞ (⇑(A i)) ∧ ContDiff ℝ ∞ (⇑(A i).symm)
  Qs : ∀ i, ContDiff ℝ ∞ (⇑(Q i)) ∧ ContDiff ℝ ∞ (⇑(Q i).symm)
  value : ∀ i x, Q i x = x + a.ψ i.val x • g x
  diff : ∀ (i : Fin (a.m+1)) x, ‖fderiv ℝ (a.ψ i.val • g) x‖ ≤ ε
  smooth : ContDiff ℝ ∞ g
  small : ∀ x, ‖g x‖ ≤ η
  support : ∀ x, 1+δ/8 < ‖x‖ → g x = 0

theorem Atlas.build [FiniteDimensional ℝ X] [Nontrivial X] (a : Atlas X) :
    ∃ d C : ℝ, 0 < d ∧ 1 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ d →
      ∃ A : Fin a.m → X ≃ₜ X, (∀ i x, 3 ≤ ‖x‖ → A i x = x) ∧
        ∀ η : ℝ, 0 ≤ η → η ≤ δ/8 → C*η ≤ 1/2 →
        ∀ g : X → X, ContDiff ℝ ∞ g → (∀ x, ‖g x‖ ≤ η) →
        (∀ x, ‖fderiv ℝ g x‖ ≤ η) → (∀ x, 1+δ/8 < ‖x‖ → g x = 0) →
        ∃ b : Data a δ η (C*η) g, b.A = A := by
  choose u d _ _ hd ha using fun i => extension (a.p i)
  have hne : (Finset.univ : Finset (Fin a.m)).Nonempty := by
    by_contra hn
    have hz := a.cover 0 (by norm_num)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hz
    exact zero_ne_one hz
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ d hne
  obtain ⟨C,hC,hQ⟩ := a.cumulative
  refine ⟨min (1/64) (d i), C, lt_min (by norm_num) (hd i), hC, ?_⟩
  intro δ hδ hδ'
  choose A hs ht _ hc hK using fun j => ha j δ hδ
    (hδ'.trans ((min_le_right ..).trans (hi j (Finset.mem_univ j))))
  refine ⟨A,hK,?_⟩
  intro η hη hη' hε g hg h0 h1 hsup
  obtain ⟨Q,hq⟩ := hQ η hη (by linarith) g hg h0 h1
  refine ⟨⟨A,Q,hδ,hδ'.trans (min_le_left ..),hη,hη',
      mul_nonneg (zero_le_one.trans hC) hη,hε,hc,fun j => ⟨hs j,ht j⟩,
      fun j => ⟨(hq j).1,(hq j).2.1⟩,fun j => (hq j).2.2.1,fun j => (hq j).2.2.2,
      hg,h0,hsup⟩,rfl⟩

namespace Data
variable {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)

def G (i : Fin a.m) := (b.Q i.castSucc).symm.trans (b.Q i.succ)

def fragment (i : Fin a.m) := ((b.A i).symm.trans (b.G i)).trans (b.A i)

def Φ : ℕ → X ≃ₜ X
  | 0 => Homeomorph.refl _
  | j+1 => if hj : j < a.m then (Φ j).trans (b.fragment ⟨j,hj⟩) else Φ j

def T (i : Fin a.m) :=
  ((b.Φ i.val).trans (affine b.δpos.le (a.p i)).symm).trans (b.Q i.castSucc).symm

lemma step (i : Fin a.m) :
    b.Φ (i.val+1) = (b.Φ i.val).trans (b.fragment i) := by
  rw [Φ,dite_eq_left i.isLt]

lemma endpoints (x : X) : b.Q 0 x = x ∧ b.Q (Fin.last a.m) x = x + g x := by
  constructor
  · rw [b.value,Fin.val_zero,a.ψ_zero,zero_smul,add_zero]
  · rw [b.value,Fin.val_last]
    by_cases hx : ‖x‖ ≤ 5/4
    · rw [a.ψ_end x hx, one_smul]
    · rw [b.support x (by linarith [b.δsmall]), smul_zero]

lemma reconstruction (i : Fin a.m) (x : X) :
    b.G i (b.Q i.castSucc x) = b.Q i.succ x := by simp [G]

lemma local_formula (i : Fin a.m) :
    (∀ x, 1-δ < ‖x‖ → b.fragment i x = x) ∧
    ∀ x, let z := (b.Q i.castSucc).symm ((affine b.δpos.le (a.p i)).symm x)
         b.fragment i x = x + (1+δ) • (a.ρ i z • g z) := by
  apply local_transport (A := b.A i) (P := b.Q i.succ) (Q := b.Q i.castSucc)
    (ψ := a.ψ i.val) b.δpos.le b.δsmall (b.act i) _ (b.value i.castSucc)
    (a.ψ_bounds _) _ (a.supp i) (fun x => (b.small x).trans b.ηsmall) b.support
  · intro x
    rw [b.value,Fin.val_succ,a.ψ_step]
  · intro x
    rw [← a.ψ_step]
    exact a.ψ_bounds _ _

lemma product_support (j : ℕ) (x : X) (hx : 1-δ < ‖x‖) : b.Φ j x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Φ]
    split
    · rw [Homeomorph.trans_apply,ih]; exact (b.local_formula _).1 x hx
    · exact ih

lemma transport (i : Fin a.m) (x : X) :
    b.Q i.castSucc (b.T i x) = (affine b.δpos.le (a.p i)).symm (b.Φ i.val x) ∧
    b.Φ (i.val+1) x = b.Φ i.val x + (1+δ) • (a.ρ i (b.T i x) • g (b.T i x)) := by
  constructor
  · simp [T]
  · rw [b.step,Homeomorph.trans_apply]
    exact (b.local_formula i).2 _

lemma product_smooth (j : ℕ) :
    ContDiff ℝ ∞ (⇑(b.Φ j)) ∧ ContDiff ℝ ∞ (⇑(b.Φ j).symm) := by
  induction j with
  | zero => exact ⟨contDiff_id,contDiff_id⟩
  | succ j ih =>
    rw [Φ]
    split
    next hj =>
      let i : Fin a.m := ⟨j,hj⟩
      exact ⟨(b.As i).1.comp (((b.Qs i.succ).1.comp
        ((b.Qs i.castSucc).2.comp (b.As i).2)).comp ih.1),
        ih.2.comp ((b.As i).1.comp ((b.Qs i.castSucc).1.comp
          ((b.Qs i.succ).2.comp (b.As i).2)))⟩
    · exact ih

end Data
end HaefligerThurston.Factor.Geometry
