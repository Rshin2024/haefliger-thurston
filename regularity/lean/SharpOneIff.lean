import SharpOne

/-! Matching degree-one obstruction and the two arities used by the word identity. -/
noncomputable section
namespace HaefligerThurston.Sharp.One
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading ExteriorAlgebra
variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing H] [LieAlgebra ℚ H]
  {G : Grading L} {D : Grading H} {a b M N : ℕ}

lemma low_boundary {z : E H} (hz : z ∈ boundaries D b M) :
    D.low (2*(b:ℤ)) z = 0 := by
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  refine pos_eq (D.low (2*(b:ℤ)) ∘ₗ D.bd M) 0 (band_pos hw) ?_
  intro t x hx
  change D.low _ (D.cut M (d x)) = 0
  rw [low_part _ (cut_part _ (d_part (by omega) hx))]
  split
  · rw [empty_pair (by omega) hx,map_zero,map_zero]
  · rfl

lemma pure_band {v : Slot G} (hv : v.wt = a) (hN : a < N) :
    word [v] ∈ G.band a N 1 := by
  have h1 : good (a:ℤ) [v] := by simp [good,hv]
  have hl : ∀ x ∈ [v], x.wt < (N:ℤ) := by simp [hv,hN]
  have hp := word_pos h1
  simp only [List.length_cons,List.length_nil] at hp
  unfold band
  rw [Submodule.mem_map]
  refine ⟨word [v],hp,?_⟩
  rw [cut_keeps hl]

lemma survives_low {v : Slot D} (hv : v.wt = a) (h : a < min (2*b) M) :
    D.low (2*(b:ℤ)) (D.cut M (word [v])) = ι ℚ v.val := by
  have hf : good (a:ℤ) [v] := by simp [good,hv]
  have ht : mass [v] < 2*(b:ℤ) := by simp [hv];omega
  have hh : ∀ x ∈ [v], x.wt < M := by simp [hv];omega
  rw [cut_keeps hh,low_part _ (word_part hf),ite_eq_left ht,word,word,mul_one]

lemma closed (v : Slot G) (N : ℕ) : G.bd N (word [v]) = 0 := by
  rw [bd,LinearMap.comp_apply,word,word,mul_one,d_single,map_zero]

lemma obstruction {F : GradedMap G D} {v : Slot G}
    (hv : v.wt = a) (ne : F.f v.val ≠ 0) (hN : a < N) (h : a < min (2*b) M) :
    ¬ Kills F a b N M := by
  intro killed
  have e := low_boundary (killed _ (pure_band hv hN) (closed v N))
  rw [F.send_word,List.map_cons,List.map_nil,survives_low (v:=F.send v) hv h,
    ι_eq_zero_iff] at e
  exact ne e

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {S T V U B T₀ : Submodule ℚ (ι → A)}

theorem first_iff (inner : Collar C T₀ T) (tc : Collar C T V)
    (vc : Collar C V U) (uc : Collar C U S) (sc : Collar C S B)
    {i : ι} {f : A} (h : axis i f ∈ T₀) (hf : f*f ≠ 0) (hN : a < N) :
    Kills (Laurent.comparison tc vc uc sc) a b N M ↔ min (2*b) M ≤ a := by
  have H := Laurent.realizes tc vc uc sc a
  constructor
  · intro hk
    by_contra! hn
    let v := (Laurent.current inner).atWt a (axis i f)
    apply obstruction (F:=Laurent.comparison tc vc uc sc) (v:=v) rfl _ hN hn hk
    intro eq
    have he := Laurent.detects inner tc vc uc sc a _ h eq
    have hz : f = 0 := by simpa [axis] using congrFun he i
    exact hf (by rw [hz,zero_mul])
  · intro h
    refine first_vanish _ (Laurent.current sc) sc.inner ?_ h N
    intro x hx
    obtain ⟨Y,hY,e⟩ := H.covers x hx
    exact ⟨Y,uc.sub (vc.sub (tc.sub hY)),e⟩

end HaefligerThurston.Sharp.One

