import FiniteCritical.ComponentLift

/-!
# Perfectness of the identity component and the based path group

The local input is FixedLocal E r. The path group conclusion is stronger
than endpoint perfectness, since an endpoint calculation alone can lose
the classes of closed paths. The proof supplies finite words in both cases.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric Set
open scoped unitInterval commutatorElement

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace T] {r : ℕ} {R : ℝ} {g : Perm E}

omit [FiniteDimensional ℝ E] in
theorem Family.conj {p : T → Perm E} (h : Family r p) (hg : Actor R g) :
    Family r (fun t => g*p t*g⁻¹) := by
  have hc {f : Perm E} (hf : Actor R f) : Family r (fun _ : T => f) :=
    ⟨⟨R,fun _ => hf.supp⟩,Jets.const (hf.regular.of_le (by simp)),fun _ => hf.back.of_le (by simp)⟩
  exact ((hc hg).mul h).mul (hc hg.inv)

def conjugate (r : ℕ) (hg : Actor R g) : Paths E r →* Paths E r where
  toFun p := ⟨fun t => g*p.val t*g⁻¹,by simp,(family p).conj hg⟩
  map_one' := by
    apply Subtype.ext
    funext t
    change g*1*g⁻¹ = 1
    simp
  map_mul' p q := by
    apply Subtype.ext
    funext t
    change g*(p.val t*q.val t)*g⁻¹ = g*p.val t*g⁻¹*(g*q.val t*g⁻¹)
    simp [mul_assoc]

theorem Lift.conj {p : Paths E r} (h : Lift p) (hg : Actor R g) :
    Lift (conjugate r hg p) := by
  obtain ⟨ps,H,hH,ha,hb,hc,hd⟩ := h
  refine ⟨ps.map fun x => (conjugate r hg x.1,conjugate r hg x.2),?_⟩
  rw [← map_eval]
  refine ⟨_,hH.conj hg,?_,?_,?_,?_⟩
  · intro t; rw [ha]; rfl
  · intro t; rw [hb]; rfl
  · intro s; rw [hc]; simp
  · intro s; rw [hd]; rfl

variable [Nontrivial E]

/-- One threshold works simultaneously for the entire small path. -/
theorem unit_threshold (hr : 1 ≤ r) (gen : FixedLocal E r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Paths E r, (∀ t, Small r 1 δ (p.val t)) → Lift p := by
  obtain ⟨m,c,C,hc,hC,h⟩ := Word.corollary_small gen (by norm_num : (1:ℝ) < 2)
  let L := (((4*m : ℕ) : ℝ)+1)*letterCost r*C
  have hL : 0 < L := by
    have := letter_pos r
    unfold L
    positivity
  let δ := min (min c (1/2)) (((1/2)/L)^2)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro p hp
  have h₁ : δ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : √δ ≤ (1/2) / L := Real.sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩
  have h₄ : (((4*m : ℕ) : ℝ)+1)*letterCost r*(C*√δ) ≤ 1/2 := by
    rw [← mul_assoc]
    exact (mul_comm L _).trans_le ((le_div_iff₀ hL).mp h₃)
  exact lift_small hr p (fun t => (hp t).mono (by norm_num : (1:ℝ) ≤ 2) h₂)
    (by positivity) h₄ (h δ hd.le h₁ _ (hp 1))

theorem lift_unit (hr : 1 ≤ r) (gen : FixedLocal E r) (p : Paths E r)
    (hs : ∀ t, Shift.Supported (closedBall (0:E) 1) (p.val t)) : Lift p := by
  obtain ⟨δ,hd,h⟩ := unit_threshold hr gen
  obtain ⟨n,_,small,eq⟩ := subdivision p hs hd
  rw [← eq]
  apply lift_prod
  intro q hq
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
  exact h _ (small k (List.mem_range.mp (List.mem_reverse.mp hk)))

/-- Transport the whole given path into the unit ball and transport the
word and homotopy back. No estimate for large conjugate paths is needed. -/
theorem lift_all (hr : 1 ≤ r) (gen : FixedLocal E r) (p : Paths E r) : Lift p := by
  obtain ⟨R,hR⟩ := (family p).support
  obtain ⟨u,hu,_,_,move⟩ := Calculus.relativeCompression E R
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hg : Actor (max R 1 + 1) (u 1) :=
    ⟨fun x hx => hu.outside _ _ (by simpa [mem_closedBall] using hx),hu.regular _,hu.back _⟩
  have hs : ∀ t, Shift.Supported (closedBall (0:E) 1) ((conjugate r hg p).val t) :=
    fun t => Calculus.conjugated_support (move.mono_right ball_subset_closedBall) (hR t)
  have k := (lift_unit hr gen _ hs).conj hg.inv
  have e : conjugate r hg.inv (conjugate r hg p) = p := by
    apply Subtype.ext
    funext t
    change (u 1)⁻¹ * (u 1 * p.val t * (u 1)⁻¹) * ((u 1)⁻¹)⁻¹ = p.val t
    simp [mul_assoc]
  rwa [e] at k

/-- A compactly supported C^r isotopy is a finite product of brackets
of based paths up to compactly supported relative homotopy. -/
theorem path_perfect (hr : 1 ≤ r) (gen : FixedLocal E r) :
    commutator (PathGroup E r) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := project_surjective E r z
  obtain ⟨ps,hp⟩ := lift_all hr gen p
  rw [(project_eq_iff _ _).mpr hp,map_eval]
  exact eval_mem _

theorem perfect (hr : 1 ≤ r) (gen : FixedLocal E r) :
    commutator (component E r) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := endpoint_surjective E r z
  obtain ⟨ps,hp⟩ := lift_all hr gen p
  have e : endpoint E r p = endpoint E r (Word.eval ps) := Subtype.ext hp.end_eq
  rw [e,map_eval]
  exact eval_mem _

end Critical.Component
