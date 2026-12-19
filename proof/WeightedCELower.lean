import WeightedCEOptimal
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Two necessary degree-two inequalities

No target boundary can have two exponents below twice its lower cutoff.
A source wedge of commuting independent fields at such exponents survives.
The second obstruction is detected by lifting the bracket. It uses total
weight max(N,2a), covering the case when the source already has zero bracket.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M} {a b N U : ℤ} {z : E L}

lemma wedge_ne_zero {x y : L} (h : LinearIndependent ℚ ![x,y]) :
    ι ℚ x * ι ℚ y ≠ 0 := by
  have indep : y ≠ 0 ∧ ∀ r : ℚ, r • y ≠ x := linearIndependent_fin2.mp h
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ indep.1
  intro e
  have q := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ L)) f) e
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,hf,map_one,mul_one,
      map_zero,sub_eq_zero,← map_smul,ExteriorAlgebra.ι_inj] at q
  exact indep.2 (f x) q

lemma low_triple (x y w : Slot G) (hx : b ≤ x.wt) (hy : b ≤ y.wt) (hw : b ≤ w.wt) :
    G.cut (2*b) (d (word [x,y,w])) = 0 := by
  have e (s t : Slot G) (hs : b ≤ s.wt) (ht : b ≤ t.wt) :
      G.cut (2*b) (ι ℚ ⁅s.val,t.val⁆) = 0 := by
    change G.cut (2*b) (ι ℚ (br s t).val) = 0
    rw [cut_single,mask_pure,ite_eq_right (show ¬ (br s t).wt < 2*b by
      change ¬ s.wt + t.wt < 2*b; omega),map_zero]
  simp only [word,mul_one,d_triple,map_sub,map_add,cut_mul,e x y hx hy,e x w hx hw,
    e y w hy hw,zero_mul,mul_zero,zero_add,sub_zero]

lemma low_d (hz : z ∈ G.pos b 3) : G.cut (2*b) (d z) = 0 := by
  refine pos_eq (G.cut (2*b) ∘ₗ d) 0 hz ?_
  intro t w hw
  refine part_eq _ _ hw ?_
  intro xs h l _
  obtain ⟨x,y,v,rfl⟩ := List.length_eq_three.mp l
  exact low_triple x y v (h _ (by simp)) (h _ (by simp)) (h _ (by simp))

lemma low_boundary (hb : 0 ≤ b) (hz : z ∈ G.band b U 3) :
    G.cut (2*b) (G.bd U z) = 0 := by
  have h := band_pos hz
  have e := d_pos hb h
  change G.cut (2*b) (G.cut U (d z)) = 0
  rcases le_total (2*b) U with le|le
  · rw [cut_comp le e,low_d h]
  · have q := cut_comp le e
    rw [low_d h,map_zero] at q
    rw [← q,map_zero]

namespace GradedMap
variable (F : GradedMap G D) {x y : Slot G}

lemma pair_nonboundary (hb : 0 ≤ b) (hx : x.wt < U) (hy : y.wt < U)
    (lx : x.wt < 2*b) (ly : y.wt < 2*b)
    (ind : LinearIndependent ℚ ![F.f x.val,F.f y.val]) :
    ¬∃ w ∈ D.band b U 3, D.bd U w = D.cut U (F.chain (word [x,y])) := by
  rintro ⟨w,hw,e⟩
  have h := low_boundary hb hw
  have q : ∀ v ∈ [F.send x,F.send y], v.wt < U := by simp [send,hx,hy]
  have r : ∀ v ∈ [F.send x,F.send y], v.wt < 2*b := by simp [send,lx,ly]
  rw [e,F.send_word,List.map_cons,List.map_cons,List.map_nil,cut_keeps q,cut_keeps r,pair_word] at h
  exact wedge_ne_zero ind h

theorem lower_obstruction (hb : 0 ≤ b) (hUN : U ≤ N) (ha : a < U) (h : a < 2*b)
    (hx : x.wt = a) (hy : y.wt = a) (comm : ⁅x.val,y.val⁆ = 0)
    (ind : LinearIndependent ℚ ![F.f x.val,F.f y.val]) :
    word [x,y] ∈ G.band a N 2 ∧ G.bd N (word [x,y]) = 0 ∧
    ¬∃ w ∈ D.band b U 3, D.bd U w = D.cut U (F.chain (word [x,y])) := by
  have g : good a [x,y] := by simp [good,hx,hy]
  have wp := word_pos g
  simp only [List.length_cons,List.length_nil] at wp
  have q : ∀ v ∈ [x,y], v.wt < N := by simp [hx,hy,show a<N by omega]
  refine ⟨Submodule.mem_map.mpr ⟨_,wp,cut_keeps q⟩,?_,
      F.pair_nonboundary hb (by omega) (by omega) (by omega) (by omega) ind⟩
  rw [bd,LinearMap.comp_apply,pair_word,d_pair,comm,map_zero,map_zero]

theorem upper_obstruction (hb : 0 ≤ b) (hUN : U ≤ N)
    (hx : a ≤ x.wt) (hy : a ≤ y.wt) (lx : x.wt < U) (ly : y.wt < U)
    (high : N ≤ x.wt+y.wt) (low : x.wt+y.wt < U+b)
    (hne : ⁅F.f x.val,F.f y.val⁆ ≠ 0) :
    word [x,y] ∈ G.band a N 2 ∧ G.bd N (word [x,y]) = 0 ∧
    ¬∃ w ∈ D.band b U 3, D.bd U w = D.cut U (F.chain (word [x,y])) := by
  have g : good a [x,y] := by simp [good,hx,hy]
  have wp := word_pos g
  simp only [List.length_cons,List.length_nil] at wp
  have q : ∀ v ∈ [x,y], v.wt < N := by simp [lx.trans_le hUN,ly.trans_le hUN]
  refine ⟨Submodule.mem_map.mpr ⟨_,wp,cut_keeps q⟩,pair_cut_d N high,?_⟩
  rw [F.send_word,List.map_cons,List.map_cons,List.map_nil]
  exact (pair_obstruction (x := F.send x) (y := F.send y) hb hUN hx hy lx ly high low hne).2.2

end GradedMap

namespace Current
variable {V : Type} [AddCommGroup V] [Module ℚ V] {r : V → V → V} {S : Submodule ℚ V}
  (C : Current G r S) (F : GradedMap G D) {a b N U : ℕ} {x y : V}

theorem lower_bound (hy : y ∈ S) (comm : r x y = 0)
    (ind : LinearIndependent ℚ ![F.f (C.T a x),F.f (C.T a y)])
    (ha : a < U) (hUN : U ≤ N) (h : a < 2*b) :
    ∃ z ∈ G.band a N 2, G.bd N z = 0 ∧
      ¬∃ w ∈ D.band b U 3, D.bd U w = D.cut U (F.chain z) := by
  have e : ⁅(C.atWt a x).val,(C.atWt a y).val⁆ = 0 := by
    change ⁅C.T a x,C.T a y⁆ = 0
    rw [C.mixed _ _ _ _ hy,comm,map_zero]
  exact ⟨_,F.lower_obstruction (a := a) (U := U) (N := N) (b := b)
    (x := C.atWt a x) (y := C.atWt a y) (by omega) (by omega) (by omega) (by omega) rfl rfl e ind⟩

theorem upper_bound (hy : y ∈ S)
    (hne : F.f (C.T (max N (2*a)) (r x y)) ≠ 0)
    (hba : b ≤ a) (hUN : U ≤ N) (h : max N (2*a) < U+b) :
    ∃ z ∈ G.band a N 2, G.bd N z = 0 ∧
      ¬∃ w ∈ D.band b U 3, D.bd U w = D.cut U (F.chain z) := by
  let X := C.atWt a x
  let Y := C.atWt (max a (N-a)) y
  have wx : X.wt = a := rfl
  have wy : Y.wt = (↑(max a (N-a)) : ℤ) := rfl
  have lie := F.lie (C.T a x) Submodule.mem_top (C.T (max a (N-a)) y) Submodule.mem_top
  rw [err,sub_eq_zero,C.mixed _ _ _ _ hy,show a+max a (N-a) = max N (2*a) by omega] at lie
  have e : ⁅F.f X.val,F.f Y.val⁆ ≠ 0 := lie.trans_ne hne
  exact ⟨_,F.upper_obstruction (a := a) (U := U) (N := N) (b := b) (x := X) (y := Y)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e⟩

end Current
end
end HaefligerThurston.WeightedCE.Grading
