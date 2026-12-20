import WidthJet

/-! Exact first homology criterion for the same coefficient comparison. -/
noncomputable section
namespace HaefligerThurston.Sharp.One
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading ExteriorAlgebra
variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing H] [LieAlgebra ℚ H]
    {G : Grading L} {D : Grading H} {a b M N : ℕ}

def boundaries (G : Grading L) (b M : ℕ) : Submodule ℚ (E L) :=
  (G.band b M 2).map (G.bd M)

def Kills (F : GradedMap G D) (a b N M : ℕ) :=
  ∀ z ∈ G.band a N 1, G.bd N z = 0 → D.cut M (F.chain z) ∈ boundaries D b M

def zeroTest (G : Grading L) (b M : ℕ) : L →ₗ[ℚ] E L ⧸ boundaries G b M :=
  (boundaries G b M).mkQ ∘ₗ G.cut M ∘ₗ ι ℚ

lemma zeroTest_pair (D : Grading H) (b M : ℕ) (p q : Slot D)
    (hp : b ≤ p.wt) (hq : b ≤ q.wt) :
    zeroTest D b M ⁅p.val,q.val⁆ = 0 := by
  have h : good (b:ℤ) [p,q] := by simp [good,hp,hq]
  have hw := word_pos h
  rw [pair_word] at hw
  change Submodule.Quotient.mk (D.cut M (ι ℚ ⁅p.val,q.val⁆)) = (0 : E H ⧸ boundaries D b M)
  rw [Submodule.Quotient.mk_eq_zero,←d_pair,←cut_d M (by omega : 0 ≤ (b:ℤ)) hw]
  exact Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨_,hw,rfl⟩,rfl⟩

variable {J A : Type} [Fintype J] [DecidableEq J] [CommRing A] [Algebra ℚ A]
    {C : Chart J A} {S : Submodule ℚ (J → A)}

lemma zeroTest_current (P : Current D (vfBracket C) S) (s : Region C S)
    {j : ℕ} (h : 2*b ≤ j) (M : ℕ) (X : J → A) (hx : X ∈ S) :
    zeroTest D b M (P.T j X) = 0 := by
  let f := zeroTest D b M ∘ₗ P.T j
  have pair (Y Z : J → A) (hz : Z ∈ S) : f (vfBracket C Y Z) = 0 := by
    have e := zeroTest_pair D b M (P.atWt b Y) (P.atWt (j-b) Z)
      (by simp [Current.atWt]) (by simp [Current.atWt];omega)
    change zeroTest D b M ⁅P.T b Y,P.T (j-b) Z⁆ = 0 at e
    rw [P.mixed _ _ _ _ hz,Nat.add_sub_of_le (by omega)] at e
    exact e
  have e := congrArg f (euler_split C X)
  rw [map_nsmul,map_sub,map_sum,pair _ _ hx,sub_zero,Finset.sum_eq_zero (fun i _ =>
    pair _ _ (s.coord _ hx i)), ← Nat.cast_smul_eq_nsmul ℚ] at e
  exact (smul_eq_zero.mp e).resolve_left (by positivity)

lemma first_vanish (F : GradedMap G D) (P : Current D (vfBracket C) S)
    (s : Region C S) (cover : F.Covered P a) (h : min (2*b) M ≤ a) (N : ℕ) :
    Kills F a b N M := by
  intro z hz _
  refine pos_map (D.cut M ∘ₗ F.chain) (band_pos hz) ?_
  intro r w hw
  refine part_map _ hw ?_
  intro xs hxs hl _
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  have ha := hxs x (by simp)
  obtain ⟨X,hX,he⟩ := cover x ha
  change D.cut M ((ExteriorAlgebra.map F.f) (word [x])) ∈ boundaries D b M
  rw [word,word,mul_one,map_apply_ι,he]
  rcases le_total (2*b) M with h'|h'
  · exact (Submodule.Quotient.mk_eq_zero _).mp
      (zeroTest_current (b:=b) (j:=x.wt.toNat) P s (by omega) M X hX)
  · have e := mask_pure M (P.atWt x.wt.toNat X)
    rw [ite_eq_right (by simp [Current.atWt];omega)] at e
    change D.mask M (P.T x.wt.toNat X) = 0 at e
    rw [cut_single,e,map_zero]
    exact Submodule.zero_mem _

end HaefligerThurston.Sharp.One
