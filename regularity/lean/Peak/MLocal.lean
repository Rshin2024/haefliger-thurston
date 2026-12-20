import Peak.MLocalAction
import Peak.MVerified
import FiniteCritical.PackScale

/-! # Independent commuting tori in every prescribed open ball -/
noncomputable section
namespace Peak.M
open Equiv Metric Critical

variable {d : Shape}

theorem Independent.conjugate_by {F : Branch → Fin d.p → D d} (hi : Independent F)
    {A : D d} (hA : ContDiff ℝ (d.d+1 : ℕ) (A : E d → E d))
    (hB : ContDiff ℝ (d.d+1 : ℕ) (A.symm : E d → E d)) :
    Independent (d:=d) (fun b => conjugate A ∘ F b) := by
  intro l t ht z i hz k w C fill
  obtain ⟨a,ha,he⟩ := fill
  let u : Fin k → Fin (d.p+1) → D d := fun j => conjugate A⁻¹ ∘ a j
  have point (ji : Fin k × Fin (d.p+1)) : ∃ B : ℕ, ctrl B (u ji.1 ji.2) := by
    obtain ⟨B,h⟩ := conjugate_ctrl (A:=A⁻¹) hB hA (ha ji.1 ji.2)
    obtain ⟨N,hN⟩ := exists_nat_ge B
    exact ⟨N,h.1.mono hN hN,h.2.mono hN hN⟩
  choose N hN using point
  apply hi l t ht z i hz k w (Finset.univ.sup N)
  refine ⟨u,?_,?_⟩
  · intro j r
    have e : (N (j,r) : ℝ) ≤ ((Finset.univ.sup N : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ (j,r)))
    exact ⟨(hN (j,r)).1.mono e e,(hN (j,r)).2.mono e e⟩
  have e := congrArg (Finsupp.mapDomain (fun b : Fin d.p → D d => conjugate A⁻¹ ∘ b)) he
  have cancel (j : Fin l) : conjugate A⁻¹ ∘ (conjugate A ∘ F (t j)) = F (t j) :=
    funext fun _ => conjugate_back _ _
  simpa only [Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
    conjugate_torus,conjugate_bd,cancel] using e

private theorem dilation_small {f : D d} {ε a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hf : Small (d.d+1) 1 (ε * a^d.d) f) :
    Small (d.d+1) a ε (conjugate (Pack.chart 0 a ha) f) := by
  let S := Pack.chart (0:E d) a ha
  have h : ContDiff ℝ (d.d+1 : ℕ) (S : E d → E d) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
  have h' : ContDiff ℝ (d.d+1 : ℕ) (S.symm : E d → E d) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
  refine ⟨(Word.conj_supported hf.supp S).mono ?_, (h.comp hf.regular).comp h',
    h.comp (hf.back.comp h'),?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    simp only [S,Pack.chart_apply,sub_zero,zero_add,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le hx)
  have eq : ((S*f*S⁻¹ : D d) : E d → E d) - id =
      Pack.zoom 0 a ((f : E d → E d) - id) := by
    funext x
    obtain ⟨y,rfl⟩ := S.surjective x
    change S (f (S.symm (S y))) - S y = a • (f (S.symm (S y)) - S.symm (S y))
    rw [Equiv.symm_apply_apply]
    simp [S,smul_sub]
  have hp : 0 < a^d.d := pow_pos ha _
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left hf.nonneg hp
  have hb : Pack.Size (d.d+1) (ε * (a^d.d)^1) ((f : E d → E d) - id) := by
    rw [pow_one]
    exact fun k hk x => hf.size x k hk
  have hz := Pack.zoom_size (hf.regular.sub contDiff_id) ha ha1 (Nat.succ_pos d.d)
    hp.le he hb (0:E d)
  rw [pow_one, pow_one, Nat.add_sub_cancel, div_self hp.ne', mul_one] at hz
  change FiniteOrderTools.Rapid.Size (((S*f*S⁻¹ : D d) : E d → E d) - id) (d.d+1) ε
  rw [eq]
  exact fun x k hk => hz k hk x


/-- Each tuple moves disjoint sets and both it and its inverse are small.
All representatives of the family fix the complement of a single compact
ball strictly inside the prescribed ball. Fillings may use the whole space. -/
theorem local_family (c : E d) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ (a ε : ℝ) (F : Branch → Fin d.p → D d),
      0 < a ∧ a < r ∧ a ≤ 1 ∧ 0 < ε ∧ ε < δ ∧
      (∀ b i, Shift.Supported (closedBall c a) (F b i) ∧
        Small (d.d+1) (a+‖c‖) ε (F b i) ∧ Small (d.d+1) (a+‖c‖) ε (F b i)⁻¹) ∧
      (∀ b i j, i ≠ j → ∀ x, F b i x = x ∨ F b j x = x) ∧
      (∀ b i j, F b i * F b j = F b j * F b i) ∧ Independent (d:=d) F := by
  let a := min (r/2) 1
  have ha : 0 < a := lt_min (half_pos hr) zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  let ε := δ / 2
  have he : 0 < ε := half_pos hδ
  obtain ⟨v,w,hv,hw,hs,hb,hsize⟩ := budget (d:=d) (ε*a^d.d) (mul_pos he (pow_pos ha _))
  have hw0 : w 0 ≤ ε*a^d.d := (hs.le_tsum 0 (fun j _ => (hw j).le)).trans
    (hb.trans (min_le_left _ _))
  obtain ⟨f,hf,hsep,hi⟩ := independent_family (d:=d) (v 0) (hv 0)
  let S := Pack.chart (0:E d) a ha
  let T := Word.translate c
  let F := fun b i => conjugate T (conjugate S (f b i))
  have hx (b i j) (hne : i ≠ j) : ∀ x, F b i x = x ∨ F b j x = x :=
    conjugate_disjoint T (conjugate_disjoint S (hsep b i j hne))
  refine ⟨a,ε,F,ha,(min_le_left _ _).trans_lt (half_lt_self hr),ha1,he,half_lt_self hδ,
    ?_,hx,?_,?_⟩
  · intro b i
    obtain ⟨h₁,h₂⟩ := hsize 0 _ (hf b i)
    have hu := dilation_small ha ha1 (h₁.mono le_rfl hw0)
    have hv := dilation_small ha ha1 (h₂.mono le_rfl hw0)
    refine ⟨(Word.conj_supported hu.supp T).mono ?_,Word.translate_small hu c,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [mem_closedBall,dist_eq_norm]
      change ‖x + c - c‖ ≤ a
      rw [add_sub_cancel_right]
      exact mem_closedBall_zero_iff.mp hx
    · change Small _ _ _ (conjugate T (conjugate S (f b i)))⁻¹
      rw [← conjugate_inv, ← conjugate_inv]
      exact Word.translate_small hv c
  · intro b i j
    by_cases hij : i = j
    · rw [hij]
    exact commuting (hx b i j hij)
  · have hS : ContDiff ℝ (d.d+1 : ℕ) (S : E d → E d) :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
    have hS' : ContDiff ℝ (d.d+1 : ℕ) (S.symm : E d → E d) :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
    have hT : ContDiff ℝ (d.d+1 : ℕ) (T : E d → E d) := contDiff_id.add contDiff_const
    have hT' : ContDiff ℝ (d.d+1 : ℕ) (T.symm : E d → E d) := contDiff_id.sub contDiff_const
    exact (hi.conjugate_by (A:=S) hS hS').conjugate_by (A:=T) hT hT'

#print axioms local_family

end Peak.M
