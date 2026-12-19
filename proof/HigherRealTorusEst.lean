import HigherRealTorusMatch

/-! Turning coefficient congruences into actual derivative bounds.
The precision exponent and spatial loss are uniform in the high order. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase AffinePlot.Sheets
open scoped ContDiff

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {n d : ℕ}
  {X Y : Vec ι J}

abbrev Maps (ι J : Type) [Fintype ι] := Data ι J → Space ι → Space ι

def points (V : Vec ι J) : Maps ι J := fun p => (change V p).fn

lemma points_at (V : Vec ι J) (p : Data ι J) (i : ι) (x : Space ι) :
    points V p x i = value x ((V i).val p) := by
  rw [points,←Map.value_coord,change_coord]

lemma points_id : points ((chart ι J).coord) = fun _ => id := by
  funext p x;ext i;rw [points_at];rfl

def Bound (n : ℕ) (F : Maps ι J) :=
  ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Data ι J) M, 1 ≤ M → p.t.val ≤ δ → Low p L → High p 1 (h+L) 0 M →
      Rapid.Size (F p) h (p.t.val^n * (C*M))

lemma coord_witness (h : Close (time ι J) n X Y) :
    ∃ W : Vec ι J, ∀ i p x, points X p x i - points Y p x i =
      p.t.val^n * value x ((W i).val p) := by
  choose W hw using (show ∀ i, ∃ w, X i-Y i = time ι J ^ n * w from h)
  refine ⟨W,fun i p x => ?_⟩
  rw [points_at,points_at]
  have e := congrArg (fun f : R ι J => value x (f.val p)) (hw i)
  exact e.trans ((congrArg (value x) (at_time_mul _ _ _)).trans (map_mul _ _ _))

theorem bound_of_close {F G : Maps ι J} (h : Close (time ι J) n X Y)
    (e : points X = F) (f : points Y = G)
    (hp : ∀ p, Periodic (standard ι) (F p - G p)) :
    Bound n (fun p => F p - G p) := by
  subst F;subst G
  obtain ⟨W,hW⟩ := coord_witness h
  have hw (i : ι) : IsPer (W i) := by
    intro p v x
    apply mul_left_cancel₀ (pow_pos p.t.property.1 n).ne'
    change p.t.val^n * value (v.val+x) ((W i).val p) = p.t.val^n * value x ((W i).val p)
    rw [← hW,← hW]
    exact congrArg (fun y : Space ι => y i) (hp p v x)
  obtain ⟨L,δ,hδ,h₀⟩ := common (F:=fun i => (W i).val) (fun _ => tame _)
  refine ⟨L,δ,hδ,fun r => ?_⟩
  obtain ⟨C,hC,h₁⟩ := high_bounds h₀ hw r
  have hn : 0 ≤ normCost ι r := by unfold normCost;positivity
  refine ⟨normCost ι r*C,mul_nonneg hn hC,fun p M hM ht hl hh => ?_⟩
  have hdiff : Difference (points X p) (points Y p) r (p.t.val^n*(C*M)) := by
    intro i
    refine ⟨K ι (p.t.val^n) * (W i).val p,?_,?_⟩
    · intro x;rw [map_mul,value_K,hW]
    · intro x
      have a := (h₁ i p M hM ht hl hh x).scale (p.t.val^n)
      rwa [abs_of_pos (pow_pos p.t.property.1 _)] at a
  have hp' := p.t.property.1
  have he := hdiff.frechet (by positivity)
    ((change X p).2.sub (change Y p).2)
  rw [show normCost ι r * (p.t.val^n*(C*M)) = p.t.val^n * (normCost ι r*C*M) by ring] at he
  exact he

lemma motion_bound (F : Motion ι J d) : Bound 1 (fun p => displacement (F.out p)) :=
  bound_of_close F.first_order (F:=fun p => action (F.out p)) (funext F.actual)
    points_id (fun p => (regular (F.out p)).per)

omit [DecidableEq ι] in
lemma per_sub {F G : Space ι → Space ι} (h : Equivariant F) (k : Equivariant G) :
    Periodic (standard ι) (F-G) := by
  intro v x
  rw [Pi.sub_apply,Pi.sub_apply,h,k,add_sub_add_left_eq_sub]

lemma output_close {F G : Data ι J → Lifts ι}
    (h : Close (time ι J) n X Y) (e : ∀ p, points X p = action (F p))
    (f : ∀ p, points Y p = action (G p)) :
    Bound n (fun p => action (F p) - action (G p)) :=
  bound_of_close h (F:=fun p => action (F p)) (G:=fun p => action (G p))
    (funext e) (funext f) (fun p => per_sub (action_deck (F p)) (action_deck (G p)))

end HaefligerThurston.TorusCalc
