import FourierSlotCompressed
/-!
# The actual actor after compression has uniform high bounds and exponentially small longitudinal motion
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open ThinArray ThinArray.Slit
variable {I : Type} {a : Weight I} {W : Witness a} {s : I→ℝ}
   {N j : ℕ} {σ : Localize.Label ι N}

variable {S : Submodule ℝ (Space ι)} {u : Axis ι} {g h : Lifts ι}
    {X : Type} {F : Gauge.Plots ι X} {r₀ : Fin (n+1)→X} {R : Gauge.Rates}
    {q : Point n→Lifts ι}


lemma constant_bounded (g : Lifts ι) :
    FiniteSlot.Bounded (FiniteSlot.shift (fun _ : Param n => g.val)) :=
  FiniteSlot.Bounded.pre (u:=displacement g)
    (FiniteSlot.Bounded.of_size (regular g).smooth (fun n => ⟨_,Tame.size g n⟩))
    (ContinuousLinearMap.snd ℝ (Param n) (Space ι))

lemma constant (g : Lifts ι) :
    FiniteSlot.Valid (fun _ : Point n => g.val) :=
  ⟨_,⟨constant_bounded g,constant_bounded g⁻¹⟩,fun _ => rfl⟩

theorem actor_valid [Nonempty ι] {L : Set (Space ι)}
    (h : Gauge.Realizes F r₀ L R d q) (hd : 0≤d) (e : d*Gauge.normCost ι R n 1≤1/2) :
    FiniteSlot.Valid (fun t => (q t).val) := by
  have h₀ : small d (Gauge.normCost ι R n) (fun t => (q t*(q (corner 0))⁻¹).val) :=
    h.normalized
  have a := (valid h₀ (Gauge.norm_nn _ _ _) hd e).1.mul (constant (q (corner 0)))
  have c : (fun t => (q t*(q (corner 0))⁻¹).val) *
      (fun _ => (q (corner 0)).val) = (fun t => (q t).val) :=
    funext fun t => congrArg (fun p : Lifts ι => p.val) (inv_mul_cancel_right (q t) (q (corner 0)))
  rwa [c] at a

theorem actor [Nonempty ι] {L : Set (Space ι)} {G : Graph.Model ι X}
    {D : Localize.Gate ι N b} (w : Localize.Moves (Localize.tolerance N b)
      D.rates L (D.scale j) G) (v : Fin (n+1)→X) (a : n≤N+2) :
    ∃ q : Point n→Lifts ι, Gauge.Realizes (Localize.actual G) v L D.rates (D.scale j) q ∧
      (∀ t, torusGauge (q t) 1≤Localize.tolerance N b) ∧
      FiniteSlot.Valid (fun t => (q t).val) := by
  obtain ⟨q,h,e⟩ := w _ v
  have a₀ := (D.ok j (Nat.zero_le b)).base
  have u := Localize.starts (ι:=ι) (R:=D.rates) a 1
  exact ⟨q,h,e,actor_valid h (D.pos _) ((mul_le_mul_of_nonneg_left u (D.pos j)).trans a₀)⟩

lemma actor_formula (v : u.vector∈S) (h : commutes (S:Set (Space ι)) (action g))
    (t : ℝ) (z : Space ι) :
    push (u.change t) g.val z-z=u.change t (displacement g z) := by
  let c := (exp (-t)-1)*⟪u.vector,z⟫
  have he : (u.change t).symm z=c • u.vector+z := (u.change_value (-t) z).trans (add_comm ..)
  have a : g.val ((u.change t).symm z)-(u.change t).symm z=displacement g z := by
    change action g _ - _=_
    rw [he,h _ (S.smul_mem c v),add_sub_add_left_eq_sub];rfl
  rw [push_apply,←a,map_sub,ContinuousLinearEquiv.apply_symm_apply]

lemma projection (v : u.vector∈S) (h : commutes (S:Set (Space ι)) (action g))
    (t : ℝ) (z : Space ι) :
    |⟪u.vector,push (u.change (-t)) g.val z-z⟫| ≤ exp (-t)*torusGauge g 1 := by
  rw [actor_formula v h,Axis.change_apply,Axis.proj,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (abs_real_inner_le_norm ..).trans (by
    rw [u.unit,one_mul];exact (Tame.size g 1 z).value)

lemma axis_shift (v : u.vector∈S) (h : commutes (S:Set (Space ι)) (action g))
    (t : ℝ) : ⇑(push (u.change t) g.val)-id =
      (u.change t).toContinuousLinearMap ∘ displacement g :=
  funext (actor_formula v h t)

lemma actor_size (v : u.vector∈S) (h : commutes (S:Set (Space ι)) (action g))
    (ht : 0≤d) (r : ℕ) :
    Rapid.Size (⇑(push (u.change (-d)) g.val)-id) r (3*torusGauge g r) := by
  rw [axis_shift v h]
  intro z k hk
  let a := (u.change (-d)).toContinuousLinearMap
  have b : ‖a‖≤3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => u.compress _ x ht)
  exact (a.norm_iteratedFDeriv_comp_left (regular g).smooth.contDiffAt (by simp)).trans
    (mul_le_mul b (Tame.size g r z k hk) (norm_nonneg _)
      (by norm_num))


end HaefligerThurston.Fourier.Slot
