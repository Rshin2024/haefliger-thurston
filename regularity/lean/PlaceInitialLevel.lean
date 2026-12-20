import PlaceInitialValue

/-!
# Choosing integral compression levels after inspecting a cycle

One proper weight is used for the slots and another for expansion.
Their difference after subtraction of both slot exponents is a
strictly positive integer at every index.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot Set Real Filter Metric
open ThinArray.Internal (insert_gap)
open ThinArray.Internal.Comparison (Length better)
open Assembly.Rates (Dominates mid mid_ge midway)

variable {I D P : Type} {a b c : Weight I}

structure Stage (a b c : Weight I) where
  scales : Scales a b
  level : I → ℕ
  positive : ∀ i, 0 < level i
  fast : Dominates (fun i => (level i:ℝ)) a.val
  width : ∀ i, c.val i = (level i:ℝ) + scales.total i

namespace Stage

variable (t : Stage a b c)

def height (i : I) : ℝ := t.level i

lemma length : Length c t.height where
  nn _ := Nat.cast_nonneg _
  le i := by rw [t.width];exact le_add_of_nonneg_right (t.scales.total_nonneg i)

include t in
lemma dominates : Dominates c.val a.val := by
  intro M hm
  filter_upwards [t.fast M hm] with i hi
  exact hi.trans (t.length.le i)

theorem choose_stage (w : Witness b) :
    ∃ a c : Weight I, Nonempty (Stage a b c) ∧ Dominates w.val c.val := by
  obtain ⟨a,⟨V⟩,hw⟩ := insert_gap w
  let s : Scales a b := ⟨V.collar,a.val,V.le,le_rfl,V.fast⟩
  let u := mid a.val w.val
  have hu := midway hw (fun i => (a.positive i).le) w.nonneg
  have hp (i) : 0 < u i := (a.positive i).trans_le (mid_ge _ _ _)
  let n := fun i => ⌈u i⌉₊
  have hn (i : I) : u i ≤ n i := Nat.le_ceil _
  have hn' (i : I) : (n i:ℝ) < u i + 1 := Nat.ceil_lt_add_one (hp i).le
  have ha (i) : a.val i ≤ (n i:ℝ) + s.total i :=
    (mid_ge _ _ i).trans ((hn i).trans (le_add_of_nonneg_right (s.total_nonneg i)))
  let c : Weight I := ⟨_,fun i => (a.positive i).trans_le (ha i),a.proper.larger ha⟩
  have hf : Dominates (fun i => (n i:ℝ)) a.val :=
    fun M hm => (hu.1 M hm).mono (fun i hi => hi.trans (hn i))
  refine ⟨a,c,⟨s,n,fun i => Nat.ceil_pos.mpr (hp i),hf,fun _ => rfl⟩,?_⟩
  intro M hm
  filter_upwards [hu.2 (4*M) (by positivity),
    a.proper.diverge.eventually (eventually_ge_atTop 1)] with i hi hi'
  have h₀ : a.val i ≤ u i := mid_ge _ _ i
  have h₁ : c.val i ≤ 4 * u i := by
    change (n i:ℝ) + s.total i ≤ _
    linarith [hn' i,s.total_bound i]
  exact (mul_le_mul_of_nonneg_left h₁ hm.le).trans (by
    rw [show M * (4 * u i) = 4*M*u i by ring]
    exact hi)

variable [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {p : ℕ}

theorem lift (z : (family b D P).complex.cycles p) :
    ∃ (a c : Weight I) (_ : Stage a b c) (x : (family c D P).complex.cycles p),
      (slots c D P).eval x.val = (slots b D P).eval z.val := by
  obtain ⟨w,hw⟩ := better ((slots b D P).project.grade p z.val z.property.1)
  obtain ⟨a,c,⟨s⟩,h⟩ := choose_stage w
  have h₀ : (slots b D P).eval z.val ∈ (slots c D P).Q.cycles p :=
    ⟨hw c h,((slots b D P).project.onCycles p z.property).2⟩
  obtain ⟨x,hx,he⟩ := (slots c D P).lift_cycle p h₀
  exact ⟨a,c,s,⟨x,hx⟩,he⟩

theorem recover_input (low : Lower b D P (p+1))
    (x : (family c D P).complex.cycles (p+1)) (z : (family b D P).complex.cycles (p+1))
    (he : (slots c D P).eval x.val = (slots b D P).eval z.val) :
    (weightInclusion t.scales.dominates D P).chain.map (p+1)
      ((weightInclusion t.dominates D P).chain.map (p+1) ((family c D P).complex.cls (p+1) x)) =
        (family b D P).complex.cls (p+1) z := by
  apply (slots b D P).project_injective (p+1) (masks_detect low)
  simp only [Assembly.ChainMap.map_cls]
  apply congrArg ((slots b D P).Q.cls _)
  apply Subtype.ext
  change (slots b D P).eval ((weightInclusion t.scales.dominates D P).linear
    ((weightInclusion t.dominates D P).linear x.val)) = _
  rw [slot_inclusion,slot_inclusion]
  exact he

end Stage
end HaefligerThurston.Placement.Linear.Initial
