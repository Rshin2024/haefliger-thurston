import FactorRealDifferenceBound

/-!
# Tame multiplication and inversion in the supported group

The finite-order threshold is common to all higher orders. The norm at
order r is the sum of ordered homogeneous norms through r. Inverting
does not cost an extra derivative.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {u v : Disk (Space I)} {r : ℕ}

def core (I : Type) [Fintype I] := 2*bottom I + 1
def mass (r : ℕ) (u : Disk (Space I)) := total μ r (displacement u)
def Tight (u : Disk (Space I)) : Prop := WithinTwo (displacement u)

omit [μ.IsAddHaarMeasure] in
lemma mass_nn (r : ℕ) (u : Disk (Space I)) : 0 ≤ mass μ r u := total_nn ..

omit [μ.IsAddHaarMeasure] in
lemma mass_mono {k r : ℕ} (hk : k ≤ r) (u : Disk (Space I)) : mass μ k u ≤ mass μ r u :=
  total_mono μ hk _

omit [μ.IsAddHaarMeasure] in
lemma mass_one (r : ℕ) : mass μ r 1 = 0 := by simp [mass,total,displacement_one,order_zero]

omit [DecidableEq I] in
lemma tight_one : Tight (1 : Disk (Space I)) := by
  rw [Tight,displacement_one]
  exact fun _ _ => rfl

omit [DecidableEq I] in
lemma Tight.mul (h : Tight u) (k : Tight v) : Tight (u*v) := by
  intro x hx
  rw [displacement_apply,mul_smul,disk_fixed_outside k _ hx,disk_fixed_outside h _ hx,sub_self]

omit [DecidableEq I] in
lemma Tight.inv (h : Tight u) : Tight u⁻¹ := by
  intro x hx
  apply sub_eq_zero.mpr
  change u⁻¹ • x = x
  exact (congrArg (fun y => u⁻¹ • y) (disk_fixed_outside h x hx).symm).trans (inv_smul_smul u x)

omit [DecidableEq I] in
lemma displacement_mul (u v : Disk (Space I)) :
    displacement (u*v) = displacement v + displacement u ∘ asHomeo v := by
  funext x
  rw [displacement_apply,mul_smul]
  change _ = (v • x - x) + (u • v • x - v • x)
  abel

omit [DecidableEq I] in
lemma asHomeo_apply (u : Disk (Space I)) (x : Space I) : asHomeo u x = u • x := rfl

omit [DecidableEq I] in
lemma smul_eq (u : Disk (Space I)) (x : Space I) : u • x = x + displacement u x := by
  rw [displacement_apply]
  abel

omit [μ.IsAddHaarMeasure] in
lemma low_mass {W : ℝ} (hW : 0 ≤ W) (hw : LowSource μ W) (ht : Tight u) :
    LowSize (displacement u) (W * mass μ (core I) u) := by
  have hs := displacement_smooth u
  have h : W * total μ (2*bottom I) (displacement u) ≤ W * mass μ (core I) u :=
    mul_le_mul_of_nonneg_left (mass_mono μ (Nat.le_succ _) _) hW
  constructor
  · intro x
    simpa only [norm_iteratedFDeriv_zero] using
      (hw.top hs ht 0 (Nat.zero_le _) x).trans h
  · exact fun x => (hw.deriv hs ht x).trans h
  · exact fun x => (hw _ hs ht 2 (by unfold bottom; omega) x).trans h

/-- A single smallness threshold for both directions of every product. -/
structure Calculus where
  W : ℝ
  K : ℕ → ℝ
  hW : 1 ≤ W
  hK : ∀ r, 1 ≤ K r
  low : ∀ u : Disk (Space I), Tight u → LowSize (displacement u) (W * mass μ (core I) u)
  chart : ∀ u : Disk (Space I), Tight u → W * mass μ (core I) u ≤ 1 →
    SmallMap (asHomeo u) (displacement u)
  inv : ∀ r, core I ≤ r → ∀ u : Disk (Space I), Tight u → W * mass μ (core I) u ≤ 1 →
    mass μ r u⁻¹ ≤ K r * mass μ r u
  mul : ∀ r, core I ≤ r → ∀ u v : Disk (Space I), Tight u → Tight v →
    W * mass μ (core I) u ≤ 1 → W * mass μ (core I) v ≤ 1 →
    mass μ r (u*v) ≤ K r * (mass μ r u + mass μ r v)

variable [Nonempty I]

theorem calculus_exists : Nonempty (Calculus μ) := by
  obtain ⟨P,hP,hp⟩ := low_source μ
  have hP' := zero_le_one.trans hP
  obtain ⟨B,hB,hb⟩ := reverse_base μ hP'
  let W := max (2*P) B
  have hW : 1 ≤ W := hB.trans (le_max_right _ _)
  have hPW : P ≤ W := (show P ≤ 2*P by linarith).trans (le_max_left _ _)
  have hBW : B ≤ W := le_max_right _ _
  have low (u : Disk (Space I)) (ht : Tight u) :
      LowSize (displacement u) (W * mass μ (core I) u) :=
    (low_mass μ hP' hp ht).mono (mul_le_mul_of_nonneg_right hPW (mass_nn ..))
  have map (u : Disk (Space I)) (ht : Tight u) (hu : W * mass μ (core I) u ≤ 1) :
      SmallMap (asHomeo u) (displacement u) := by
    apply disk_smallMap
    intro x
    have e := (mul_le_mul_of_nonneg_right (le_max_left (2*P) B)
      (mass_nn μ (core I) u)).trans hu
    linarith only [e,(low_mass μ hP' hp ht).first x]
  have costs (r : ℕ) (hr : core I ≤ r) :
      ∃ K : ℝ, 1 ≤ K ∧
      (∀ u : Disk (Space I), Tight u → W * mass μ (core I) u ≤ 1 →
        mass μ r u⁻¹ ≤ K * mass μ r u) ∧
      (∀ u v : Disk (Space I), Tight u → Tight v →
        W * mass μ (core I) u ≤ 1 → W * mass μ (core I) v ≤ 1 →
        mass μ r (u*v) ≤ K * (mass μ r u + mass μ r v)) := by
    obtain ⟨D,hD,hd⟩ := disk_total μ r
    obtain ⟨X,hX,hx⟩ := reverse_tame μ (by unfold core bottom at hr; omega : 3 ≤ r)
    obtain ⟨Y,hY,hy⟩ := tame_product μ hP hp (by norm_num : (1:ℝ) ≤ 2)
      (by unfold core at hr; omega : 2*bottom I < r)
    let K := max 1 (max (D*(X*(B+1))) (D*(2+Y)))
    have h₁ : D*(X*(B+1)) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have h₂ : D*(2+Y) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hD' := zero_le_one.trans hD
    have hB' := zero_le_one.trans hB
    have hX' := zero_le_one.trans hX
    refine ⟨K,le_max_left _ _,?_,?_⟩
    · intro u ht hu
      have h₃ := map u ht hu
      have hg (j : ℕ) (hj : j ≤ 3) (x : Space I) :
          ‖iteratedFDeriv ℝ j (displacement u) x‖ ≤ P*mass μ (core I) u := by
        exact (hp.top (displacement_smooth u) ht j (by unfold bottom; omega) x).trans
          (mul_le_mul_of_nonneg_left (mass_mono μ (Nat.le_succ _) _) hP')
      obtain ⟨ha,ha',hz⟩ := hb h₃ ht (mass_nn μ (core I) u)
        ((mul_le_mul_of_nonneg_right hBW (mass_nn ..)).trans hu) hg
      have hl := hx h₃ ht ha ha' hz
      apply (hd u⁻¹).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (mass_nn μ r u))
      rw [mul_assoc D,mul_assoc X,add_mul B,one_mul]
      exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (mass_mono μ hr _) hB') le_rfl) hX')) hD'
    · intro u v ht ht' hu hv
      have hs (w : Disk (Space I)) (hw : W * mass μ (core I) w ≤ 1) :
          P * total μ (2*bottom I) (displacement w) ≤ 1 :=
        (mul_le_mul hPW (mass_mono μ (Nat.le_succ _) w) (mass_nn ..)
          (zero_le_one.trans hW)).trans hw
      have hc := hy ((map v ht' hv).change ht') (displacement_smooth u) ht (hs u hu) (hs v hv)
        (fun x => ((low u ht).first x).trans hu)
      apply (hd (u*v)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (add_nonneg (mass_nn ..) (mass_nn ..)))
      rw [displacement_mul,mul_assoc D,add_mul 2]
      apply mul_le_mul_of_nonneg_left _ hD'
      apply hc.trans
      norm_num
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((order_le_total μ le_rfl _).trans (le_add_of_nonneg_left (mass_nn ..))) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mass_mono μ (Nat.sub_le _ _) _)) hY)
  choose! K hk hi hm using costs
  refine ⟨⟨W,fun r => max 1 (K r),hW,fun _ => le_max_left _ _,low,map,?_,?_⟩⟩
  · intro r hr u ht hu
    simpa only [max_eq_right (hk r hr)] using hi r hr u ht hu
  · intro r hr u v ht ht' hu hv
    simpa only [max_eq_right (hk r hr)] using hm r hr u v ht ht' hu hv

end HaefligerThurston.Factor.Concrete
