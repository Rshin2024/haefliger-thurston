import PrefixBernstein
/-!
# Fourier support, normalization and reality

The vanishing condition is on the actual torus coefficients. We prove
this for the transformed output too. No formal identification of a finite
series with its coefficient function is assumed.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℝ} {f g : Space ι → ℂ}

lemma coeff_unique (hf : Continuous f) (hg : Continuous g)
    (hp : Periodic (standard ι) f) (hq : Periodic (standard ι) g)
    (he : ∀ m, coeff f m = coeff g m) : f = g := by
  have hn : coeff (f-g) = 0 := by
    funext m
    have a := Blend.integrable ((char_smooth (-freq m)).continuous.mul hf)
    have b := Blend.integrable ((char_smooth (-freq m)).continuous.mul hg)
    simp only [coeff,Lift.coefficient,Pi.sub_apply,mul_sub,Pi.zero_apply]
    exact (integral_sub a b).trans (sub_eq_zero.mpr (he m))
  have hs : Summable (coeff (f-g)) := hn.symm ▸ summable_zero
  have hper : Periodic (standard ι) (f-g) := by
    intro v x;rw [Pi.sub_apply,hp v,hq v,Pi.sub_apply]
  funext x
  have e := sum_lift (hf.sub hg) hper hs x
  change HasSum (fun m => coeff (f-g) m * char (freq m) x) ((f-g) x) at e
  apply sub_eq_zero.mp
  simpa only [hn,Pi.zero_apply,zero_mul,tsum_zero,Pi.sub_apply] using e.tsum_eq.symm

namespace Blend
omit [DecidableEq ι] in
lemma char_unit (ι : Type) [Fintype ι] : char (freq (0:ι → ℤ)) = fun _ => 1 := by
  have e : freq (0:ι → ℤ) = 0 := by ext i; simp [freq]
  funext x; simp [char,e]

lemma coeff_char (k m : ι → ℤ) :
    coeff (char (freq k)) m = if k=m then (volume.real (cell ι):ℂ) else 0 := by
  simp only [coeff,Lift.coefficient,char_neg]
  simp_rw [mul_comm (conj _)]
  exact orthogonal _ _

lemma volume_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    volume.real (cell ι) = 1 := by
  have e : Trig 0 (char (freq (0:ι → ℤ))) := by
    refine ⟨char_smooth _ |>.continuous,(freq_dual _).per,fun m hm => ?_⟩
    rw [coeff_char,ite_eq_right]
    intro h
    subst m
    have h₀ : freq (0:ι → ℤ) = 0 := by ext i; simp [freq]
    simp [h₀] at hm
  have h := e.expansion 0
  have hm : (0:ι → ℤ) ∈ band ι 0 := by
    have h₀ : freq (0:ι → ℤ) = 0 := by ext i; simp [freq]
    exact band_iff.mpr (by rw [h₀,norm_zero])
  rw [sum_eq_single_of_mem _ hm,char_unit] at h
  · rw [←char_unit ι,coeff_char,ite_eq_left rfl,char_unit,mul_one] at h
    apply Complex.ofReal_injective;rw [Complex.ofReal_one];exact h.symm
  · intro m _ hn
    rw [coeff_char,ite_eq_right hn.symm,zero_mul]

lemma coeff_poly (s : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) (m : ι → ℤ) :
    coeff (polyChar s a) m = if m ∈ s then a m else 0 := by
  unfold polyChar
  rw [coeff_sum s (fun k x => a k * char (freq k) x)
    (fun k _ => continuous_const.mul (char_smooth (freq k)).continuous)]
  simp only [coeff_mul,coeff_char,volume_one,Complex.ofReal_one,mul_ite,mul_one,mul_zero]
  exact Finset.sum_ite_eq' _ _ _

lemma band_neg {m : ι → ℤ} : -m ∈ band ι T ↔ m ∈ band ι T := by
  rw [band_iff,band_iff,neg_freq,norm_neg]

lemma fraction_neg (T : ℝ) (m : ι → ℤ) : fraction T (-m) = fraction T m := by
  suffices count T (-m) = count T m by rw [fraction,fraction,this]
  have e (m j : ι → ℤ) (hj : j ∈ inner ι T) (hm : m+j ∈ outer ι T) :
      -j ∈ inner ι T ∧ -m + -j ∈ outer ι T := by
    rw [←neg_add]
    exact ⟨band_neg.mpr hj,band_neg.mpr hm⟩
  apply card_bij (fun j _ => -j)
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact mem_filter.mpr (by simpa only [neg_neg] using e (-m) j ha hb)
  · exact fun _ _ _ _ h => neg_injective h
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact ⟨-j,mem_filter.mpr (e m j ha hb),neg_neg _⟩

omit [DecidableEq ι] in
lemma coeff_conj (h : ∀ x, conj (f x) = f x) (m : ι → ℤ) :
    conj (coeff f m) = coeff f (-m) := by
  rw [coeff,coeff,Lift.coefficient,Lift.coefficient,←integral_conj,neg_freq]
  simp only [map_mul,h,←char_neg]

end Blend

namespace Cutoff
variable (P : Cutoff ι T)

lemma smooth (f : Space ι → ℂ) : ContDiff ℝ ∞ (P.truncate f) :=
  ContDiff.sum fun _ _ => contDiff_const.mul (char_smooth _)

lemma periodic (f : Space ι → ℂ) : Periodic (standard ι) (P.truncate f) := by
  intro v x
  exact Finset.sum_congr rfl fun k _ => by rw [(freq_dual k).per v]

lemma symbol (f : Space ι → ℂ) (m : ι → ℤ) :
    coeff (P.truncate f) m = P.χ m * coeff f m := by
  rw [show P.truncate f = Blend.polyChar (box ι (2*T)) (fun k => P.χ k * coeff f k) from rfl,
    Blend.coeff_poly]
  split
  · rfl
  · rename_i hm;rw [P.outer m hm,zero_mul]

lemma trig (f : Space ι → ℂ) (h : ∀ m, 2*T < ‖freq m‖ → P.χ m = 0) :
    Trig (2*T) (P.truncate f) := by
  refine ⟨(P.smooth f).continuous,P.periodic f,fun m hm => ?_⟩
  rw [P.symbol,h m hm,zero_mul]

end Cutoff

namespace Blend
lemma finite (ht : 0 ≤ T) (f : Space ι → ℂ) : Trig (2*T) ((cutoff ι ht).truncate f) :=
  (cutoff ι ht).trig f fun m hm => by
    change (↑(fraction T m):ℂ) = 0;rw [off m hm,Complex.ofReal_zero]

lemma real (ht : 0 ≤ T) (hf : ∀ x, conj (f x) = f x) (x : Space ι) :
    conj ((cutoff ι ht).truncate f x) = (cutoff ι ht).truncate f x := by
  let u := (cutoff ι ht).truncate f
  have h := finite ht f
  have he (k : ι → ℤ) : conj (coeff u k) = coeff u (-k) := by
    unfold u
    rw [Cutoff.symbol,Cutoff.symbol,map_mul,coeff_conj hf k]
    change conj (↑(fraction T k):ℂ) * _ = (↑(fraction T (-k)):ℂ) * _
    rw [Complex.conj_ofReal,fraction_neg]
  rw [h.expansion x,map_sum]
  apply sum_bij (fun k _ => -k)
  · exact fun _ hk => band_neg.mpr hk
  · exact fun _ _ _ _ e => neg_injective e
  · exact fun k hk => ⟨-k,band_neg.mpr hk,neg_neg k⟩
  · intro k _
    rw [map_mul,neg_freq,char_neg]
    exact congrArg (fun c => c * conj (char (freq k) x)) (he k)

end Blend
end HaefligerThurston.Prefix.Phase
