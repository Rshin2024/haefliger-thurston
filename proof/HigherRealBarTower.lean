import HigherRealBarComparison

/-!
# The universal finite-template induction

X j is the group of normalized arguments in arity j. G i j is the
BCH group of fields in stage i and arity j. Substitution acts on both.
Doing the first boundary in X lets the ordinary bar identity d²=0
carry all the simplicial cancellations, including the two outer faces.
-/

noncomputable section
namespace HaefligerThurston.IntegralBar
open Module Finsupp

structure Tower where
  X : ℕ → Type
  G : ℕ → ℕ → Type
  [xgroup : ∀ j, Group (X j)]
  [ggroup : ∀ i j, Group (G i j)]
  raw : ∀ j, Fin j → X j
  input : ∀ i j, X j →* G i j
  step : ∀ i j, G i j →* G (i+1) j
  replace : ∀ {j r}, (Fin j → X r) → X j →* X r
  send : ∀ i {j r}, (Fin j → X r) → G i j →* G i r
  generators : ∀ {j r} (x : Fin j → X r), replace x ∘ raw j = x
  input_natural : ∀ i {j r} (x : Fin j → X r),
    (send i x).comp (input i j) = (input i r).comp (replace x)
  compose : ∀ i {j r t} (x : Fin r → X t) (y : Fin j → X r),
    (send i x).comp (send i y) = send i (replace x ∘ y)
  input_step : ∀ i j, (step i j).comp (input i j) = input (i+1) j
  send_step : ∀ i {j r} (x : Fin j → X r),
    (send (i+1) x).comp (step i j) = (step i r).comp (send i x)

attribute [instance] Tower.xgroup Tower.ggroup

namespace Tower
variable (D : Tower)

abbrev Value (n : ℕ) := Chains ℤ (D.G n n) (n+1)
abbrev Sequence := ∀ n, D.Value n

def applyAt {n : ℕ} (P : D.Value n) (j : ℕ) :
    Chains ℤ (D.X j) n →ₗ[ℤ] Chains ℤ (D.G n j) (n+1) :=
  linearCombination ℤ (fun x : Fin n → D.X j => push (D.send n x) P)

lemma apply_gen {n j : ℕ} (P : D.Value n) (x : Fin n → D.X j) :
    D.applyAt P j (gen ℤ x) = push (D.send n x) P := by
  rw [applyAt,gen,linearCombination_single,one_smul]

lemma apply_natural {n j r : ℕ} (P : D.Value n) (x : Fin j → D.X r) (v : Chains ℤ (D.X j) n) :
    push (D.send n x) (D.applyAt P j v) = D.applyAt P r (push (D.replace x) v) := by
  have h : (push (D.send n x)).comp (D.applyAt P j) =
      (D.applyAt P r).comp (push (D.replace x)) := by
    apply Hopf.by_basis
    intro y
    change push _ (D.applyAt P j (gen ℤ y)) = D.applyAt P r (push _ (gen ℤ y))
    rw [apply_gen,push_comp,D.compose,push_gen,apply_gen]
  exact LinearMap.congr_fun h v

/-- The degree n+1 obstruction in the old stage, before projection. -/
def defect (P : D.Sequence) (n : ℕ) : Chains ℤ (D.G n (n+1)) (n+1) :=
  push (D.input n (n+1)) (gen ℤ (D.raw (n+1))) -
    D.applyAt (P n) (n+1) (d (gen ℤ (D.raw (n+1))))

def Equation (P : D.Sequence) (n : ℕ) : Prop :=
  d (P (n+1)) = push (D.step n (n+1)) (D.defect P n)

lemma evaluated {P : D.Sequence} {n : ℕ} (h : D.Equation P n)
    (j : ℕ) (z : Chains ℤ (D.X j) (n+1)) :
    d (D.applyAt (P (n+1)) j z) = push (D.input (n+1) j) z -
      push (D.step n j) (D.applyAt (P n) j (d z)) := by
  have he : d.comp (D.applyAt (P (n+1)) j) =
      push (D.input (n+1) j) - (push (D.step n j)).comp ((D.applyAt (P n) j).comp d) := by
    apply Hopf.by_basis
    intro x
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    change d (D.applyAt (P (n+1)) j (gen ℤ x)) = push _ (gen ℤ x) -
      push _ (D.applyAt _ _ (d (gen ℤ x)))
    rw [apply_gen,push_d,h,push_comp,D.send_step,←push_comp,defect,map_sub,
      push_comp,D.input_natural,←push_comp,push_gen (D.replace x),D.generators,D.apply_natural,
      ←push_d,push_gen (D.replace x),D.generators,map_sub,push_comp,D.input_step]
  exact LinearMap.congr_fun he z

lemma closed (P : D.Sequence) (n : ℕ) (h : ∀ m < n, D.Equation P m) :
    d (D.defect P n) = 0 := by
  cases n with
  | zero => exact d_zero _
  | succ n =>
    rw [defect,map_sub,push_d,D.evaluated (h n (by omega)),square,map_zero,map_zero,
      sub_zero,sub_self]

/-- No transition requires an a priori family of coherent fillings. -/
theorem templates (q : ℕ) (zero : ∀ n < q, Kills (D.step n (n+1)) (n+1)) :
    ∃ P : D.Sequence, P 0 = 0 ∧ ∀ n < q, D.Equation P n := by
  induction q with
  | zero => exact ⟨0,rfl,by simp⟩
  | succ q ih =>
    obtain ⟨P,hP,h⟩ := ih fun n hn => zero n (by omega)
    obtain ⟨w,hw⟩ := zero q (by omega) q rfl (D.defect P q) (D.closed P q h)
    refine ⟨Function.update P (q+1) w,?_,?_⟩
    · rw [Function.update_of_ne (by omega : (0:ℕ) ≠ q+1),hP]
    intro n hn
    by_cases e : n=q
    · subst n
      rw [Equation,Function.update_self,defect,Function.update_of_ne (by omega : q ≠ q+1)]
      exact hw
    · rw [Equation,Function.update_of_ne (by omega : n+1 ≠ q+1),defect,
        Function.update_of_ne (by omega : n ≠ q+1)]
      exact h n (by omega)

theorem templates_on_all_tuples (q : ℕ) (zero : ∀ n < q, Kills (D.step n (n+1)) (n+1)) :
    ∃ P : D.Sequence, P 0 = 0 ∧ (∀ n < q, D.Equation P n) ∧
      ∀ n < q, ∀ j, ∀ z : Chains ℤ (D.X j) (n+1),
        d (D.applyAt (P (n+1)) j z) = push (D.input (n+1) j) z -
          push (D.step n j) (D.applyAt (P n) j (d z)) := by
  obtain ⟨P,hP,h⟩ := D.templates q zero
  exact ⟨P,hP,h,fun n hn => D.evaluated (h n hn)⟩

end Tower
end HaefligerThurston.IntegralBar
