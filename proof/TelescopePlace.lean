import PathsGrade
import DiagramArrowMap

/-! Transport of columns into a direct sum, including a degree shift. -/
noncomputable section
namespace HaefligerThurston.Telescope
open Wall Paths Refinement Finsupp
variable {A M I J K : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {x : I →₀ A} {v : I →₀ M}

def place (f : I → J) : (I →₀ M) →+ (J →₀ M) :=
  liftAddHom fun i => singleAddHom (f i)

lemma place_one (f : I → J) (i : I) (z : M) :
    place f (single i z) = single (f i) z := liftAddHom_apply_single _ _ _

lemma place_off (f : I → J) (v : I →₀ M) {j : J} (e : ∀ i, j ≠ f i) :
    place f v j = 0 := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i z v _ _ ih => rw [map_add,place_one,add_apply,single_eq_of_ne (e i),ih,add_zero]

lemma place_at {f : I → J} (hf : Function.Injective f) (v : I →₀ M) (i : I) :
    place f v (f i) = v i := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j z v _ _ ih =>
    rw [map_add,place_one,add_apply,ih,add_apply]
    by_cases e : i=j
    · subst j; rw [single_eq_same,single_eq_same]
    · rw [single_eq_of_ne (hf.ne e),single_eq_of_ne e]

lemma place_grade {f : I → J} (e : ∀ i, l (f i) = h i + r) (w : x ∈ graded L h n) :
    place f x ∈ graded L l (n+r) := by
  apply column_mem
  intro i hi
  rw [place_one]
  obtain ⟨t,u⟩ := degree_entry w i hi
  exact single_degree _ _ (by rw [e];omega) u

lemma place_low {f : I → J} (e : ∀ i, l (f i) = h i + r) (w : x ∈ low A h n) :
    place f x ∈ low A l (n+r) := by
  apply column_mem
  intro i hi
  rw [place_one]
  exact single_low _ (by rw [e]; exact Nat.add_lt_add_right (low_iff.mp w _ hi) _)

lemma place_total (W : Left L M) {f : I → J} (e : ∀ i, l (f i) = h i + r)
    (w : v ∈ W.totalGrade h n) : place f v ∈ W.totalGrade l (n+r) := by
  apply each_mem
  intro i hi
  rw [place_one]
  obtain ⟨t,u⟩ := W.entry w i hi
  exact W.single_grade (by rw [e];omega) u

lemma place_right (f : I → J) (a : A) (v : I →₀ A) :
    place f (act a v) = act a (place f v) := by
  apply column_eq ((place f).comp (act a)) ((act a).comp (place f))
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,act_single,place_one,place_one,act_single]

lemma place_attach (W : Left L M) (f : I → J) (u : I →₀ A) (a : M) :
    W.attach (place f u) a = place f (W.attach u a) := by
  apply column_eq ((W.atCoeff a).comp (place f)) ((place f).comp (W.atCoeff a))
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,place_one,W.atCoeff_single,W.atCoeff_single,
    place_one]

end HaefligerThurston.Telescope
