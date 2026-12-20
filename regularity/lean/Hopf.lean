import HopfDirect
import HopfCoordinates
import HopfInput
import HopfLaw

/-!
# Fixed finite words from the two sharp jet comparisons

The two maps on Lie homology vanish by `Width.stages`. In the strongest
theorem, `universal_words`, the passage to integral group homology is
proved directly from the finite multiplication laws. We retain the
separate rational comparison route in `jet_words`.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Summation Sharp

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

theorem rational_words [Group.IsNilpotent H]
    (i : A →* B) (p : G →* H) (l r m : B →* G) (x : A)
    (d₁ : Dilation.Admits B) (d₂ : Dilation.Admits H)
    (h₁ : rationalMap i 1 = 0) (h₂ : rationalMap p 2 = 0)
    (faces : l (i x) * r (i x) = m (i x)) :
    ∃ (s : Word B) (t : Word (FreeGroup H)),
      FreeGroup.prod (freeVal s) = i x ∧
      defect (p.comp l) (p.comp r) (p.comp m) s = val t ∧
      ∀ e ∈ t, FreeGroup.prod e.2 = 1 :=
  fixed_words i p l r m x (Dilation.integral_one i d₁ h₁)
    (Dilation.integral_two p d₂ h₂) faces

/-- Applied to the two concrete jet truncations. In arity one the
lower threshold drops from 4 to 2 with upper cutoff N+1; in arity
two the thresholds drop from 2 to 1 and N+1 to N. -/
theorem jet_words [Group.IsNilpotent H]
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {s₀ s₁ s₂ : ℝ} (hs : 0 ≤ s₀) (h : s₀ < s₁) (k : s₁ < s₂)
    {N : ℕ} (hN : 4 < N)
    (i : A →* B) (p : G →* H) (l r m : B →* G) (x : A)
    (d₁ : Dilation.Admits B) (d₂ : Dilation.Admits H)
    (sw₁ : Comparison (projected ((Width.system ι).inclusion (Fin 1 × ι) hs h)
      (show (2:ℕ) ≤ 4 by decide) (le_refl (N+1))) i 1)
    (sw₂ : Comparison (projected ((Width.system ι).inclusion (Fin 2 × ι) (hs.trans h.le) k)
      (show (1:ℕ) ≤ 2 by decide) (show N ≤ N+1 by omega)) p 2)
    (faces : l (i x) * r (i x) = m (i x)) :
    ∃ (s : Word B) (t : Word (FreeGroup H)),
      FreeGroup.prod (freeVal s) = i x ∧
      FreeGroup.map (p.comp l) (freeVal s) *
        FreeGroup.map (p.comp r) (freeVal s) *
        (FreeGroup.map (p.comp m) (freeVal s))⁻¹ = val t ∧
      ∀ e ∈ t, FreeGroup.prod e.2 = 1 := by
  obtain ⟨u,v⟩ := Width.stages ι hs h k hN
  exact rational_words i p l r m x d₁ d₂ (sw₁.zero u) (sw₂.zero v) faces

section FiniteOrder

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {s₀ s₁ s₂ : ℝ} (hs : 0 < s₀) (h : s₀ < s₁) (k : s₁ < s₂)
    {N : ℕ} (hN : 4 < N) {ts : Terms}
    (X : Stage ts (Jet ι 1 s₀ 4 (N+1)) A) (Y : Stage ts (Jet ι 1 s₁ 2 (N+1)) B)
    (U : Stage ts (Jet ι 2 s₁ 2 (N+1)) G) (V : Stage ts (Jet ι 2 s₂ 1 N) H)
    (l r m : Jet ι 1 s₁ 2 (N+1) →ₗ⁅ℚ⁆ Jet ι 2 s₁ 2 (N+1))
    (ht : Normalized ts)

include X Y U V ht hN

/-- Actual integral group homology of the two stage maps. No comparison
square, group homology calculation or torsion assertion is an input. -/
theorem stage_homology :
    induced (X.map Y (first ι hs.le h N)) 1 = 0 ∧
    induced (U.map V (second ι (hs.le.trans h.le) k N)) 2 = 0 := by
  let X' : Positive ts (Input.grading ι 1 s₀) (N+1:ℕ) (Int.natCast_nonneg 4) A :=
    ⟨X,by norm_num,ht⟩
  let Y' : Positive ts (Input.grading ι 1 s₁) (N+1:ℕ) (Int.natCast_nonneg 2) B :=
    ⟨Y,by norm_num,ht⟩
  let U' : Positive ts (Input.grading ι 2 s₁) (N+1:ℕ) (Int.natCast_nonneg 2) G :=
    ⟨U,by norm_num,ht⟩
  let V' : Positive ts (Input.grading ι 2 s₂) N (Int.natCast_nonneg 1) H :=
    ⟨V,by norm_num,ht⟩
  obtain ⟨u,v⟩ := Width.stages ι hs.le h k hN
  exact ⟨(Positive.integral_projection X' Y'
    ((Width.system ι).inclusion (Fin 1 × ι) hs.le h) (by norm_num) le_rfl).1 u,
    (Positive.integral_projection U' V'
    ((Width.system ι).inclusion (Fin 2 × ι) (hs.le.trans h.le) k) (by norm_num) (by omega)).2 v⟩

/-- The free alphabets are the concrete Lie algebras of truncated
supported differential polynomials, with the specified product law. -/
theorem polynomial_words (x : Jet ι 1 s₀ 4 (N+1))
    (faces : law ts (l (first ι hs.le h N x)) (r (first ι hs.le h N x)) =
       m (first ι hs.le h N x)) :
    ∃ (s : Word (Jet ι 1 s₁ 2 (N+1))) (t : Word (FreeGroup (Jet ι 2 s₂ 1 N))),
      FreeGroup.lift Y.exp (freeVal s) = Y.exp (first ι hs.le h N x) ∧
      substituted ((second ι (hs.le.trans h.le) k N).comp l)
        ((second ι (hs.le.trans h.le) k N).comp r)
        ((second ι (hs.le.trans h.le) k N).comp m) s = val t ∧
      ∀ e ∈ t, FreeGroup.lift V.exp e.2 = 1 := by
  let a := first ι hs.le h N
  let b := second ι (hs.le.trans h.le) k N
  let i := X.map Y a
  let p := U.map V b
  have compat (f : Jet ι 1 s₁ 2 (N+1) →ₗ⁅ℚ⁆ Jet ι 2 s₁ 2 (N+1)) (z) :
      (p.comp (Y.map U f)) (Y.exp z) = V.exp ((b.comp f) z) := by
    rw [MonoidHom.comp_apply,Stage.map_exp]
    exact U.map_exp V b (f z)
  have hf : (Y.map U l) (i (X.exp x)) * (Y.map U r) (i (X.exp x)) =
      (Y.map U m) (i (X.exp x)) := by
    rw [show i (X.exp x) = Y.exp (a x) from X.map_exp Y a x,
      Stage.map_exp,Stage.map_exp,Stage.map_exp,← U.product]
    exact congrArg U.exp faces
  obtain ⟨h₁,h₂⟩ := stage_homology ι hs h k hN X Y U V ht
  have hw := fixed_words i p (Y.map U l) (Y.map U r) (Y.map U m) (X.exp x) h₁ h₂ hf
  rw [show i (X.exp x) = Y.exp (a x) from X.map_exp Y a x] at hw
  exact coordinates Y.exp V.exp (compat l) (compat r) (compat m) hw

/-- The fixed words of the manuscript, on the actual universal input
T⁴ χ u. The three differential substitutions are supplied as Lie maps.
Their required values are specified only on that one input. -/
theorem universal_words
    (left : l (Input.atOne ι hs h hN) = Input.atTwo ι hs h hN 0)
    (right : r (Input.atOne ι hs h hN) = Input.atTwo ι hs h hN 1)
    (merge : m (Input.atOne ι hs h hN) =
      law ts (Input.atTwo ι hs h hN 0) (Input.atTwo ι hs h hN 1)) :
    ∃ (s : Word (Jet ι 1 s₁ 2 (N+1))) (t : Word (FreeGroup (Jet ι 2 s₂ 1 N))),
      FreeGroup.lift Y.exp (freeVal s) = Y.exp (Input.atOne ι hs h hN) ∧
      substituted ((second ι (hs.le.trans h.le) k N).comp l)
        ((second ι (hs.le.trans h.le) k N).comp r)
        ((second ι (hs.le.trans h.le) k N).comp m) s = val t ∧
      ∀ e ∈ t, FreeGroup.lift V.exp e.2 = 1 := by
  have hf : law ts (l (first ι hs.le h N (Input.source ι hs hN)))
      (r (first ι hs.le h N (Input.source ι hs hN))) =
      m (first ι hs.le h N (Input.source ι hs hN)) := by
    rw [Input.first_source,left,right,merge]
  have hw := polynomial_words ι hs h k hN X Y U V l r m ht (Input.source ι hs hN) hf
  rw [Input.first_source] at hw
  exact hw

end FiniteOrder

/-- Fully in Lie coordinates. A normalized finite bracket polynomial,
its associativity on the four jet algebras and the three substitutions
suffice. No group structure or comparison theorem is assumed. -/
theorem associative_words (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {s₀ s₁ s₂ : ℝ} (hs : 0 < s₀) (h : s₀ < s₁) (k : s₁ < s₂)
    {N : ℕ} (hN : 4 < N) {ts : Terms} (ht : Normalized ts)
    (hX : AssociativeOn ts (Jet ι 1 s₀ 4 (N+1)))
    (hY : AssociativeOn ts (Jet ι 1 s₁ 2 (N+1)))
    (hU : AssociativeOn ts (Jet ι 2 s₁ 2 (N+1)))
    (hV : AssociativeOn ts (Jet ι 2 s₂ 1 N))
    (l r m : Jet ι 1 s₁ 2 (N+1) →ₗ⁅ℚ⁆ Jet ι 2 s₁ 2 (N+1))
    (left : l (Input.atOne ι hs h hN) = Input.atTwo ι hs h hN 0)
    (right : r (Input.atOne ι hs h hN) = Input.atTwo ι hs h hN 1)
    (merge : m (Input.atOne ι hs h hN) =
      law ts (Input.atTwo ι hs h hN 0) (Input.atTwo ι hs h hN 1)) :
    ∃ (s : Word (Jet ι 1 s₁ 2 (N+1))) (t : Word (FreeGroup (Jet ι 2 s₂ 1 N))),
      Exp.eval hY (freeVal s) = Input.atOne ι hs h hN ∧
      substituted ((second ι (hs.le.trans h.le) k N).comp l)
        ((second ι (hs.le.trans h.le) k N).comp r)
        ((second ι (hs.le.trans h.le) k N).comp m) s = val t ∧
      ∀ e ∈ t, Exp.eval hV e.2 = 0 := by
  obtain ⟨s,t,e,d,v⟩ := universal_words ι hs h k hN (Exp.stage hX) (Exp.stage hY)
    (Exp.stage hU) (Exp.stage hV) l r m ht left right merge
  exact ⟨s,t,congrArg Exp.log e,d,fun p hp => congrArg Exp.log (v p hp)⟩

end HaefligerThurston.Hopf
