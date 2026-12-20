import RapidGlue

/-! Produce the actual local splitting recipe from quantitative
factorization on each support ball. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation
open Filter Metric
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {J : ℕ}

def recipe {G : Type} [Group G] (w : G → Word G) (J : ℕ) : Word (G → G) :=
  (List.range J).map (fun k => (fun g => (entry (w g) k).1,fun g => (entry (w g) k).2))

lemma recipe_eval {G : Type} [Group G] (w : G → Word G) (J : ℕ) (g : G) :
    val (rowAt (recipe w J) g) = run (fun k => ⁅(entry (w g) k).1,(entry (w g) k).2⁆) J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [recipe,List.range_succ,List.map_append,rowAt,onWord,List.map_append,val_append,run_succ]
    rw [← ih,List.map_singleton,List.map_singleton,val_singleton]
    rfl

structure Choice (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (b J : ℕ) where
  list : Diff E → Word (Diff E)
  width : ∀ g, (list g).length ≤ J
  valid : ∀ {u : ℕ → Diff E}, Sequences u →
    ∀ᶠ i in atTop, Inside (u i).val b → val (list (u i)) = u i
  series : ∀ {u : ℕ → Diff E}, Sequences u → ∀ k,
    Sequences (fun i => (entry (list (u i)) k).1) ∧
    Sequences (fun i => (entry (list (u i)) k).2)

def Estimate.choice {b : ℕ} (Q : Estimate E b J) : Choice E b J :=
  ⟨Q.list,Q.width,Q.valid,Q.series⟩

namespace Choice
variable (P : ∀ b, Choice E b J)

def result (g : Diff E) := (P (radius g)).list g

lemma result_germ {u : ℕ → Diff E} (h : Sequences u) :
    ∀ᶠ i in atTop, val (rowAt (recipe (result P) J) (u i)) = u i := by
  obtain ⟨N,hN⟩ := radius_bound h
  have p : ∀ᶠ i in atTop, ∀ k ∈ Set.Iic N, Inside (u i).val k →
      val ((P k).list (u i)) = u i :=
    (eventually_all_finite (Set.finite_Iic N)).mpr fun k _ => (P k).valid h
  filter_upwards [p] with i hi
  rw [recipe_eval,result, val_padded _ _ ((P (radius (u i))).width (u i))]
  exact hi _ (hN i) (radius_fit _)

lemma recipe_allowed {u : ℕ → Diff E} (h : Sequences u) :
    (scale E).Allowed (recipe (result P) J) u := by
  obtain ⟨N,hN⟩ := radius_bound h
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  constructor
  · exact scale_iff.mpr (series_select (x:=fun b i => (entry ((P b).list (u i)) k).1)
      (fun b => ((P b).series h k).1) (k:=fun i => radius (u i)) hN)
  · exact scale_iff.mpr (series_select (x:=fun b i => (entry ((P b).list (u i)) k).2)
      (fun b => ((P b).series h k).2) (k:=fun i => radius (u i)) hN)

def splitting : (scale E).Splitting where
  w := recipe (result P) J
  preserves _ h := recipe_allowed P (scale_iff.mp h)
  valid b := by
    obtain ⟨m,hm⟩ := (scale E).uniform
      (P:=fun g _ => val (rowAt (recipe (result P) J) g) = g)
      (fun _ _ h _ => result_germ P (scale_iff.mp h)) b
    exact ⟨m,fun x hx => hm x hx x hx⟩

end Choice

def Factors (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :=
  ∃ J : ℕ, ∀ b : ℕ, Nonempty (Estimate E b J)

lemma Factors.splitting (h : Factors E) : Nonempty (scale E).Splitting := by
  obtain ⟨J,q⟩ := h
  exact ⟨Choice.splitting (fun b => (q b).some.choice)⟩

end HaefligerThurston.Rapid
