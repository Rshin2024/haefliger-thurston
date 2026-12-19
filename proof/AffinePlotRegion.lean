import AffinePlotInitial
import AffinePlotMove

/-!
# Controlled normalized inputs in a prescribed region

The support restriction passes through every ordered subtuple
and through the affine lift. Restricting a signed expression to
the support of its sum does not increase its absolute width.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Set Finsupp Refinement.Tuples Real Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n p m k r N : ℕ} {V : Set E} {A W T : ℝ}

lemma InRegion.pull {σ : Plot E n} (h : InRegion V σ) (v : Fin (m+1) → Point n) :
    InRegion V (σ.pull v) := by
  intro t
  rw [Plot.pull_apply]
  exact (h _).mul (h _).inv

def regional (V : Set E) (n : ℕ) := supported ℤ ℤ (InRegion V : Plot E n → Prop)

lemma regional_draw {σ : Plot E n} (h : InRegion V σ) (m : ℕ) (z : Raw (Point n)) :
    draw σ m z ∈ regional V m := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | neg _ ih => rw [map_neg]; exact Submodule.neg_mem _ ih
  | add _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | of l =>
    change draw _ _ (word l) ∈ _
    by_cases e : l.length = m+1
    · obtain ⟨v,rfl⟩ := vector_of_length l e
      rw [draw_vector]
      exact single_mem_supported ℤ 1 (h.pull v)
    · rw [draw,render_zero _ e]
      exact Submodule.zero_mem _

lemma regional_split {v : Chain E n} (h : v ∈ regional V n) (k : ℕ) :
    split n k v ∈ regional V n := by
  apply supported_linear
  intro σ hσ
  change split n k (atom σ) ∈ _
  rw [split_atom]
  exact regional_draw (h hσ) _ _

lemma restrict_built {P Q : Plot E n → Prop} {v : Chain E n} (h : Built atom P N v)
    (hq : ∀ σ ∈ v.support, Q σ) : Built atom (fun σ => P σ ∧ Q σ) N v := by
  classical
  let F : Chain E n →ₗ[ℤ] Chain E n :=
    linearCombination ℤ (fun σ => if Q σ then atom σ else 0)
  have e : F v = v := by
    apply on_support F LinearMap.id
    intro σ hσ
    rw [show F = _ from rfl,linearCombination_single,one_smul,ite_eq_left (hq σ hσ)]
    rfl
  rw [← e]
  apply h.map F.toAddMonoidHom
  intro σ hσ
  change Built _ _ _ (F (atom σ))
  unfold F
  rw [atom,linearCombination_single,one_smul]
  by_cases q : Q σ
  · rw [ite_eq_left q]
    exact .atom ⟨hσ,q⟩
  · rw [ite_eq_right q]
    exact Built.zero.le (Nat.zero_le _)

def LocalInput (V : Set E) (r : ℕ) (δ : ℝ) (v : Fin (p+1) → Diff E) :=
  Input 1 (max r 1) δ v ∧ ∀ i, Fixes V (v i)

structure LocalInitial (V : Set E) (p r : ℕ) (A W T : ℝ) (z : Bar (Diff E)) : Prop where
  small : exp (-A*T) ≤ 1/4
  cycle : barBoundary z = 0
  count : ∃ N : ℕ, (N : ℝ) ≤ exp (W*T) ∧
    Built (bar (n:=p)) (LocalInput V r (exp (-A*T))) N z

lemma LocalInitial.initial {z : Bar (Diff E)} (h : LocalInitial V p r A W T z) :
    Initial p 1 r A W T z := by
  obtain ⟨m,he,hh⟩ := h.count
  exact ⟨h.small,h.cycle,m,he,hh.enlarge (fun _ h => h.1)⟩

lemma LocalInitial.signed {z : Bar (Diff E)} (h : LocalInitial V p r A W T z) :
    ∃ l : List (Bool × (Fin (p+1) → Diff E)),
      (l.length : ℝ) ≤ exp (W*T) ∧
      (∀ x ∈ l, LocalInput V r (exp (-A*T)) x.2) ∧
      (l.map (fun t => if t.1 then bar t.2 else -bar t.2)).sum = z := by
  obtain ⟨_,he,hh⟩ := h.count
  obtain ⟨l,hl,hp,hz⟩ := hh.signed
  exact ⟨l,(Nat.cast_le.mpr hl).trans he,hp,hz⟩

variable [FiniteDimensional ℝ E]

lemma local_lift {v : Fin (p+1) → Diff E} {δ : ℝ} (h : LocalInput V r δ v) (hd : δ ≤ 1/4) :
    liftBar p (bar v) ∈ regional V p := by
  have hc := h.1.close hd
  rw [lift_close hc,normalizePlots_atom]
  apply regional_draw
  intro t x hx
  have e (i) : orient v i • x = x := ((h.2 i).mul (h.2 (Fin.last p)).inv) x hx
  change (affine (orient v)).val t • x = x
  rw [affine_action hc.small (orient_last _)]
  simp only [e,mix_const]

lemma LocalInitial.lift {z : Bar (Diff E)} (h : LocalInitial V p r A W T z) :
    liftBar p z ∈ regional V p := by
  obtain ⟨N,he,hh⟩ := h.count
  have hd := h.small
  clear h he
  induction hh with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | atom he => exact local_lift he hd
  | neg _ ih => rw [map_neg]; exact Submodule.neg_mem _ ih
  | add _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | le _ _ ih => exact ih

end HaefligerThurston.AffinePlot.Stairs
