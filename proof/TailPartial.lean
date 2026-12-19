import TailPairs

/-!
# Integral partial contraction of the reduced fiber chains

The only homological input here is an elementwise cycle-filling property
in positive degrees below p. We build an additive degree-raising map
one degree at a time on normalized bar generators.
-/

namespace HaefligerThurston.Tail.Bar

open Refinement Refinement.Tuples

noncomputable section

variable {K : Type} [Group K]

def Vanishes (K : Type) [Group K] (p : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < p → ∀ z ∈ grade K n, diff K z = 0 →
    ∃ w ∈ grade K (n+1), diff K w = z

def Raises (H : Bar K →+ Bar K) : Prop :=
  ∀ n : ℕ, ∀ z ∈ grade K n, H z ∈ grade K (n+1)

def low (K : Type) [Group K] : Bar K →+ Bar K := push (1 : K →* K)

def remnant (H : Bar K →+ Bar K) : Bar K →+ Bar K :=
  AddMonoidHom.id (Bar K) - low K - (diff K).comp H - H.comp (diff K)

lemma remnant_apply (H : Bar K →+ Bar K) (z : Bar K) :
    remnant H z = z - low K z - diff K (H z) - H (diff K z) := rfl

lemma remnant_diff (H : Bar K →+ Bar K) (z : Bar K) :
    diff K (remnant H z) = remnant H (diff K z) := by
  simp only [remnant_apply,low,map_sub,diff_sq,← push_diff,map_zero,sub_zero]

lemma diff_zero_grade {z : Bar K} (hz : z ∈ grade K 0) : diff K z = 0 := by
  apply AddSubgroup.mem_bot.mp
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [AddSubgroup.mem_bot]
  match xs with
  | [] => simp
  | [x] => rw [gen,diff_proj,d_point,map_zero]
  | _::_::_ => simp at l

lemma grade_remnant {H : Bar K →+ Bar K} (h : Raises H) {n : ℕ} {z : Bar K}
    (hz : z ∈ grade K n) : remnant H z ∈ grade K n := by
  rw [remnant_apply]
  refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _
    (AddSubgroup.sub_mem _ hz (push_grade _ hz)) (diff_grade (h _ _ hz))) ?_
  cases n with
  | zero => rw [diff_zero_grade hz,map_zero]; exact AddSubgroup.zero_mem _
  | succ n => exact h _ _ (diff_grade hz)

lemma low_singleton (x : K) : low K (gen [x]) = gen [x] := by
  rw [low,push_gen]
  have e := gen_translate [(1 : K)] x
  rw [List.map_cons,List.map_nil,one_mul] at e
  exact e.symm

lemma low_higher (x y : K) (xs : List K) : low K (gen (x::y::xs)) = 0 := by
  rw [low,push_gen]
  exact gen_degenerate (.repeated 1 _)

lemma low_grade {z : Bar K} (hz : z ∈ grade K 0) : low K z = z := by
  change low K z = AddMonoidHom.id _ z
  apply eq_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  match xs with
  | [] => simp
  | [x] => exact low_singleton x
  | _::_::_ => simp at l

def partialFill (n : ℕ) (z : Bar K) : Bar K := by
  classical
  exact if z = 0 then 0 else
    if h : ∃ w ∈ grade K (n+1), diff K w = z then Classical.choose h else 0

@[simp] lemma partialFill_zero (n : ℕ) : partialFill n (0 : Bar K) = 0 := by
  simp [partialFill]

lemma partialFill_grade (n : ℕ) (z : Bar K) : partialFill n z ∈ grade K (n+1) := by
  unfold partialFill
  split
  · exact AddSubgroup.zero_mem _
  · split
    next h => exact (Classical.choose_spec h).1
    · exact AddSubgroup.zero_mem _

lemma partialFill_spec {n : ℕ} {z : Bar K} (h : ∃ w ∈ grade K (n+1), diff K w = z) :
    diff K (partialFill n z) = z := by
  unfold partialFill
  split
  next e => rw [map_zero,e]
  · exact (Classical.choose_spec h).2

def improve (n : ℕ) (H : Bar K →+ Bar K) : Bar K →+ Bar K :=
  lift (fun xs => if xs.length = n+1 then partialFill n (remnant H (gen xs)) else 0)
    (by simp) (fun _ h => by simp [gen_degenerate h]) (fun _ _ => by simp)

lemma improve_gen (n : ℕ) (H : Bar K →+ Bar K) (xs : List K) :
    improve n H (gen xs) =
      if xs.length = n+1 then partialFill n (remnant H (gen xs)) else 0 := lift_gen _ _ _ _ _

lemma improve_other (H : Bar K →+ Bar K) {n m : ℕ} (e : m ≠ n)
    {z : Bar K} (hz : z ∈ grade K m) : improve n H z = 0 := by
  apply AddSubgroup.mem_bot.mp
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [improve_gen,ite_eq_right (by omega)]
  exact AddSubgroup.zero_mem _

lemma improve_raises (n : ℕ) (H : Bar K →+ Bar K) : Raises (improve n H) := by
  intro m z hz
  by_cases e : m = n
  · subst m
    apply map_of_span _ hz
    rintro w ⟨xs,l,rfl⟩
    rw [improve_gen,ite_eq_left l]
    exact partialFill_grade _ _
  · rw [improve_other H e hz]
    exact AddSubgroup.zero_mem _

/-- The error vanishes below p. It need only be a cycle at p. -/
structure Partial (H : Bar K →+ Bar K) (p : ℕ) : Prop where
  raises : Raises H
  exactBelow : ∀ n, n < p → ∀ z ∈ grade K n, remnant H z = 0

namespace Partial

variable {H : Bar K →+ Bar K} {p : ℕ} (P : Partial H p)

lemma cycle (P : Partial H p) {z : Bar K} (hz : z ∈ grade K p) :
    diff K (remnant H z) = 0 := by
  rw [remnant_diff]
  cases p with
  | zero => rw [diff_zero_grade hz,map_zero]
  | succ n => exact P.exactBelow n (by omega) _ (diff_grade hz)

lemma improves (P : Partial H p) (h : Vanishes K (p+1)) (hp : 0 < p) {z : Bar K}
    (hz : z ∈ grade K p) : diff K (improve p H z) = remnant H z := by
  change ((diff K).comp (improve p H)) z = _
  apply eq_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [AddMonoidHom.comp_apply,improve_gen,ite_eq_left l]
  exact partialFill_spec (h p hp (by omega) _ (grade_remnant P.raises (gen_grade l))
    (P.cycle (gen_grade l)))

theorem extend (P : Partial H p) (h : Vanishes K (p+1)) (hp : 0 < p) :
    Partial (H + improve p H) (p+1) := by
  constructor
  · intro n z hz
    rw [AddMonoidHom.add_apply]
    exact AddSubgroup.add_mem _ (P.raises _ _ hz) (improve_raises _ _ _ _ hz)
  · intro n hn z hz
    have d : improve p H (diff K z) = 0 := by
      cases n with
      | zero => rw [diff_zero_grade hz,map_zero]
      | succ n => exact improve_other H (m := n) (by omega) (diff_grade hz)
    have t : remnant (H + improve p H) z = remnant H z - diff K (improve p H z) := by
      rw [remnant_apply,remnant_apply,AddMonoidHom.add_apply,AddMonoidHom.add_apply,d,
        add_zero,map_add]
      abel
    rw [t]
    by_cases e : n = p
    · subst n
      rw [P.improves h hp hz,sub_self]
    · rw [P.exactBelow n (by omega) _ hz,improve_other H e hz,map_zero,sub_zero]

end Partial

theorem partial_exists {p : ℕ} (hp : 0 < p) (h : Vanishes K p) :
    ∃ H : Bar K →+ Bar K, Partial H p := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      refine ⟨0,⟨fun _ _ _ => AddSubgroup.zero_mem _,?_⟩⟩
      intro i hi z hz
      have t : i = 0 := by omega
      subst i
      rw [remnant_apply,low_grade hz]
      simp
    · have hn : 0 < n := by omega
      obtain ⟨H,P⟩ := ih hn (fun a ha l => h a ha (by omega))
      exact ⟨_,P.extend h hn⟩

end
end HaefligerThurston.Tail.Bar
