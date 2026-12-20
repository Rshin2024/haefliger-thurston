import FirstOrder.PSquares
import FirstOrder.PAdmissible
import FirstOrder.MProject

/-! Remove higher horizontal columns while preserving the actual root row. -/
namespace HTFirst.Horizontal
open FiniteOrderTools FiniteOrderTools.Assembly FiniteOrderTools.Refinement

private theorem signed {A : Type} [AddCommGroup A] (j : ℕ) (x : A) :
    sign A j x = (-1 : ℤ)^j • x := by
  induction j with
  | zero => simp
  | succ j ih => rw [sign_succ,ih,pow_succ',mul_smul,neg_one_smul]

/-- The argument needs the row identities only up to degree p. The remaining
row vanishes because the true slot complex is reduced at degree zero. -/
theorem reduce_slots {T G V : Type} [AddCommGroup G] [AddCommGroup V]
    {p : ℕ} (D : Horizontal T) (L : Slots T G V) (H : D.Admissible L)
    (δ : G →+ G) (hδ : ∀ t, L.d t = δ) (low : Layout.Lower (fun _ => L) p)
    {F : Rows T G} {root : T → G}
    (hf : F ∈ degree (fun _ => L) (p+1))
    (hom : ∀ j t, D.deg t ≠ j → F j t = 0)
    (eq : ∀ j, j ≤ p → D.gather (F (j+1)) + (-1 : ℤ)^j • L.Q.d (F j) =
      if j = 0 then root else 0) :
    ∃ v ∈ L.Q.chain (p+1), ∃ y ∈ L.Q.cycles p,
      root = L.Q.d v + D.gather (clip {t | D.deg t = 1} y) := by
  have ident (j : ℕ) (hj : j ≤ p) :
      (D.layout L H).boundary (p+1) F j = if j = 0 then root else 0 := by
    rw [D.boundary_apply L H F hf.2 j (by omega), D.hmap_on (j+1) _ (hom _), signed]
    exact eq j hj
  have hb : Below 0 ((D.layout L H).boundary (p+1) F) := by
    intro j hj
    rcases le_or_gt j p with h|h
    · rw [ident j h,ite_eq_right (by omega)]
    · exact ((D.layout L H).down hf).2 j h
  have h0 : (D.layout L H).boundary (p+1) F 0 = root := by
    simpa only [ite_true] using ident 0 (Nat.zero_le _)
  have sq := D.layout_squares L H δ hδ p
  obtain ⟨w,hw,bw,dw⟩ := (D.layout L H).reduce sq low hf hb
  have d1 : L.Q.d (w 1) = 0 :=
    (D.layout L H).closed_top (k:=1) (by omega) (by decide) hw bw (by rw [dw]; exact hb)
  have h1 : w 1 ∈ L.Q.chain p := hw.1 1
  refine ⟨w 0,hw.1 0,w 1,(L.Q.cycle p).mpr ⟨h1,d1⟩,?_⟩
  rw [← h0,← dw,D.boundary_apply L H w hw.2 0 (Nat.zero_le _),Refinement.sign_zero,add_comm]
  rfl

/-- Finite-fiber pullback and masking make the projected array complex
admissible for every bounded incoming matrix. -/
theorem admissible {T : Type} (D : Horizontal T) (n : ℕ) (I : Type) :
    D.Admissible (slots n I T) := by
  intro q x hx
  exact D.gather_mem _ (fun _ h S => (slots n I T).masked q h S)
    (fun s hs => project_partial s hs q) x hx

/-- The reduction specialized to the genuine first-order arrays. -/
theorem reduce {T I : Type} {n p : ℕ} (D : Horizontal T)
    (low : Layout.Lower (fun _ => slots n I T) p)
    {F : Rows T (X n I).A} {root : T → (X n I).A}
    (hf : F ∈ degree (fun _ => slots n I T) (p+1))
    (hom : ∀ j t, D.deg t ≠ j → F j t = 0)
    (eq : ∀ j, j ≤ p → D.gather (F (j+1)) + (-1 : ℤ)^j • (slots n I T).Q.d (F j) =
      if j = 0 then root else 0) :
    ∃ v ∈ (slots n I T).Q.chain (p+1), ∃ y ∈ (slots n I T).Q.cycles p,
      root = (slots n I T).Q.d v + D.gather (clip {t | D.deg t = 1} y) :=
  D.reduce_slots (slots n I T) (D.admissible n I) (X n I).d (fun _ => rfl) low hf hom eq

end HTFirst.Horizontal
