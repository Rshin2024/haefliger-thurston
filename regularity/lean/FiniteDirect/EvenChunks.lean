import FiniteDirect.EvenData
import FiniteCritical.ComponentStraight

/-! # Equal steps of the straight displacement path

Each increment is composed on the right with the inverse endpoint chart.
The resulting cost is the finite-order chain-rule constant divided by the
number of steps. The threshold is independent of that number.
-/

noncomputable section
namespace HTFamily.G.Packing

open Critical
open FiniteOrderTools.Rapid
open scoped ContDiff

private theorem telescope {n N : ℕ} (F : Fin (N+1) → D n) (g : Fin N → D n)
    (h : ∀ i, g i * F i.succ = F i.castSucc) :
    ((List.finRange N).map g).prod * F (Fin.last N) = F 0 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.prod_append, List.prod_singleton, mul_assoc]
    have e : g (Fin.last m) * F (Fin.last (m+1)) = F (Fin.last m).castSucc :=
      h (Fin.last m)
    rw [e]
    exact ih (fun j => F j.castSucc) (g ∘ Fin.castSucc) (fun j => h j.castSucc)

private theorem chunks_aux (n r N : ℕ) (hr : 1 ≤ r) (hN : 0 < N) (ε : ℝ)
    (he : ε < 1) (hinv : 2 * Calculus.cost r * ε ≤ 1)
    (f : D n) (hf : Small r 1 ε f) :
    ∃ g : Fin N → D n, (∀ i, Small r 1 (step r N ε) (g i)) ∧
      ((List.finRange N).map g).prod = f := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  let t (i : Fin (N+1)) : ℝ := 1 - (i.val : ℝ) / N
  let d := Pack.disp f
  have hd : ContDiff ℝ r d := hf.regular.sub contDiff_id
  have path (i : Fin (N+1)) :
      ∃ F : D n, Small r 1 ε F ∧ Pack.disp F = t i • d := by
    rcases subsingleton_or_nontrivial (E n) with hs|hnt
    · exact ⟨f,hf,funext fun _ => hs.elim _ _⟩
    have ht : 0 ≤ t i := by
      apply sub_nonneg.mpr
      apply (div_le_one hNR).mpr
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have ht' : t i ≤ 1 := sub_le_self _ (by positivity)
    have hb : Size (t i • d) r ε :=
      Calculus.size_mono (Component.scaled_size hd hf.size _ ht) le_rfl
        (mul_le_of_le_one_left hf.nonneg ht')
    obtain ⟨F,hF,hreg,hi⟩ := Pack.small_perm hr (hd.const_smul (t i)) hb he
    refine ⟨F,⟨?_,hreg,hi,?_⟩,hF⟩
    · intro x hx
      have hx' : d x = 0 := sub_eq_zero.mpr (hf.supp x hx)
      simp only [Pack.perm_eq_add_disp F x,hF,hx',smul_zero,add_zero]
    · change Size (Pack.disp F) r ε
      rw [hF]
      exact hb
  choose F hF hdisp using path
  have h0 : F 0 = f := by
    apply Component.disp_inj
    rw [hdisp, show t 0 = 1 by simp [t], one_smul]
  have h1 : F (Fin.last N) = 1 := by
    apply Component.disp_inj
    rw [hdisp, show t (Fin.last N) = 0 by simp [t,hNR.ne'], zero_smul]
    change (0 : E n → E n) = id - id
    rw [sub_self]
  let g (i : Fin N) := F i.castSucc * (F i.succ)⁻¹
  have hinc (i : Fin N) : g i * F i.succ = F i.castSucc := inv_mul_cancel_right _ _
  refine ⟨g,?_,?_⟩
  · intro i
    have hsmall : Small r 1 1 ((F i.succ)⁻¹) := ((hF _).inv hinv).mono le_rfl hinv
    have hprod := (hF i.castSucc).mul hsmall le_rfl
    refine ⟨hprod.supp,hprod.regular,hprod.back,?_⟩
    have hdiff : t i.castSucc - t i.succ = 1 / (N:ℝ) := by
      simp only [t,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      ring
    have eq : Pack.disp (g i) = ((1 / (N:ℝ)) • d) ∘ ((F i.succ)⁻¹ : D n) := by
      funext x
      let y := (F i.succ)⁻¹ x
      have hy : F i.succ y = x := (F i.succ).apply_symm_apply x
      have eval (j) : F j y = y + t j • d y := by
        rw [Pack.perm_eq_add_disp,hdisp,Pi.smul_apply]
      change F i.castSucc y - x = (1 / (N:ℝ)) • d y
      calc
        _ = F i.castSucc y - F i.succ y := by rw [hy]
        _ = _ := by rw [eval,eval,add_sub_add_left_eq_sub,← sub_smul,hdiff]
    change Size (Pack.disp (g i)) r _
    rw [eq]
    have h := Calculus.size_comp (hd.const_smul (1 / (N:ℝ))) hsmall.regular
      (Component.scaled_size hd hf.size _ (by positivity)) hsmall.size
    have hcost : (r.factorial : ℝ) * (1 / (N:ℝ) * ε) * (1+1)^r = step r N ε := by
      unfold step cost
      ring
    rw [hcost] at h
    exact h
  · have h := telescope F g hinc
    rwa [h1,mul_one,h0] at h

/-- For every positive order and positive step count the ordered factors
of the prescribed size multiply exactly to the given permutation. -/
theorem chunks (n r N : ℕ) (hr : 1 ≤ r) (hN : 0 < N) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ f : D n,
    Small r 1 ε f → ∃ g : Fin N → D n, (∀ i, Small r 1 (step r N ε) (g i)) ∧
      ((List.finRange N).map g).prod = f := by
  have hc := Calculus.cost_ge r
  have hp : 0 < 2 * Calculus.cost r := by linarith
  refine ⟨1 / (2 * Calculus.cost r),by positivity,?_⟩
  intro ε hε he f hf
  have hinv : 2 * Calculus.cost r * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp he
  have hs : ε < 1 := by nlinarith
  exact chunks_aux n r N hr hN ε hs hinv f hf

#print axioms chunks

end HTFamily.G.Packing
