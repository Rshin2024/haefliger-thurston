import ThinInternalCopies

/-!
# Moving the initial block of copies to the terminal block

One compact conjugator suffices on each finite list, even when there
is no bound on the passive support of all elements of the group.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Set Tail

variable {I D P E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] {a b : Weight I} {w : Witness a}

def slide (v : E) : Equiv.Perm E :=
  ⟨fun z => z+v,fun z => z-v,fun _ => add_sub_cancel_right _ _,fun _ => sub_add_cancel _ _⟩

lemma constant_field {v : I → E} (h : Assembly.Rates.Rapid w.val (fun i => ‖v i‖)) :
    Field w (fun i (_ : E) => v i) := by
  refine ⟨fun _ => contDiff_const,fun _ => ⟨_,h,?_⟩⟩
  intro i z k _
  by_cases e : k = 0
  · rw [e,norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero]
    exact norm_nonneg _

lemma rapid_slide {v : I → E} (h : Assembly.Rates.Rapid w.val (fun i => ‖v i‖)) :
    Fast w (fun i => slide (v i)) := by
  have e : drift (fun i => slide (v i)) = fun i _ => v i :=
    funext fun _ => funext fun _ => add_sub_cancel_left _ _
  have l : drift (fun i => slide (v i))⁻¹ = fun i _ => -v i := by
    funext i z
    change z - v i - z = -v i
    abel
  rw [Fast,e,l]
  exact ⟨constant_field h,constant_field (v:=fun i => -v i) (by simpa using h)⟩

lemma finite_cap (f : G →* fixed w D P) (s : List G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ s, ∀ i, Fixes (box D P (w.val i) R) (row (f x) i) := by
  choose r hr hs using fun x : G => (row_over (f x)).supports
  obtain ⟨S,hS⟩ := (s.finite_toSet.image r).exists_le
  exact ⟨max 0 S,le_max_left ..,fun x hx i => fixes_le (hs x i)
    (box_le le_rfl (hr x) ((hS _ ⟨x,hx,rfl⟩).trans (le_max_right ..)))⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

theorem inner_fixed {f g : G →* fixed w D P} {φ : I → Equiv.Perm (D × P)}
    (h : Fast w φ) (he : ∀ x, ∀ᶠ i in cofinite,
      φ i * (row (f x) i).val * (φ i)⁻¹ = (row (g x) i).val) (s : List G) :
    ∃ t : fixed w D P, ∀ x ∈ s, t * f x * t⁻¹ = g x := by
  obtain ⟨R,hr,hR⟩ := finite_cap f s
  obtain ⟨y,hy,hf,hg⟩ := (thin_cuttable a D P).localize h hr
  obtain ⟨v,hv,e⟩ := compact_representative hy hf
  refine ⟨atRate hv,?_⟩
  intro x hx
  apply Subtype.ext
  change germ v * (f x).val * (germ v)⁻¹ = (g x).val
  rw [← row_eq (f x),← row_eq (g x),← map_inv,← map_mul,← map_mul,germ_eq]
  filter_upwards [e,hg,he x] with i hi hj hk
  apply Subtype.ext
  have hv' (z) (hz : z ∈ box D P (w.val i) R) : φ i z = (v i).val z := by
    rw [← hj.1 _ hz,← hi]
    rfl
  exact (Region.agree_conj hv' (z:=(row (f x) i).val) (hR x hx i)).trans hk

namespace Track

variable (T : Track a b D) {s t : I → Finset ℕ}

omit [FiniteDimensional ℝ D] in
lemma step_fast (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Fast T.collar (fun i => slide (T.jump P i 1)) :=
  rapid_slide (by simp only [T.jump_step];exact T.distance_rate)

theorem move_block (hs : T.Valid s) (ht : T.Valid t)
    (he : ∀ i, t i = (s i).image Nat.succ) (u : List (tails b D P)) :
    ∃ m : fixed T.collar D P, ∀ x ∈ u, m * T.copies hs x * m⁻¹ = T.copies ht x := by
  apply inner_fixed (T.step_fast P) _ u
  intro x
  obtain ⟨x,rfl⟩ := project_surjective b D P x
  filter_upwards [T.copies_apply hs x,T.copies_apply ht x] with i hi hj
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.ext
  intro z
  change act (row (T.copies hs (project b x)) i) z + T.jump P i 1 =
    act (row (T.copies ht (project b x)) i) (z + T.jump P i 1)
  rw [hi,hj,he,T.paste_step]

end Track
end HaefligerThurston.ThinArray.Internal
