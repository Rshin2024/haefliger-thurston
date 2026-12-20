import FourierSlotGap
/-!
# Compact and whole-sheet support for the same compressed physical observations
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

open Graph Graph.Color
variable {N j : ℕ} {M : Localize.Markers ι N} {a : ι→ℝ} {R : Set ι}
    {σ : Localize.Label ι N} {L : Space ι ≃L[ℝ] Space ι}
    {g h : Palette ι (Set ι) (Fin (n+1))}
    {p : Wrapped a Sheet.color d A g} {q : Wrapped a Sheet.color d B h}
    {E : Set (Graph.Ω ι)} {z y : Space ι}


variable {P : Wrapped (first σ) Sheet.color d A g}
    {Q : Wrapped (first σ) Sheet.color d B h}
    {t : ℝ} {s : Axis ι}


lemma tube_at (e : k≤b) (p : σ.Protected Set.univ)
    (h : project z∉Localize.protect σ.walls (Localize.tolerance N b) k)
    (c : Sheet.color (Sheet.index (first σ) z)=∅) (l : ‖y-z‖≤band N/8)
    (hs : s.vector∈σ.directions) (ht : 0≤t) :
    s.change (-t) y∈tube σ.walls (first σ) (σ.reserved:Set ι) s t := by
  have v := (norm_le_norm_sub_add y z).trans
    (add_le_add l (Sheet.core_bound _ (Color.primary σ) c))
  have h₁ : ‖y‖≤(Fintype.card ι:ℝ)+1 := by linarith [(spaced N).small]
  refine ⟨(s.compress _ _ ht).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)),?_,
    inside p e h c l (s.protects hs _)⟩
  rw [Axis.change_apply,Axis.proj,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (abs_real_inner_le_norm ..).trans
  rw [s.unit,one_mul,size]
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

variable (c₁ : Color.Good (Localize.protect σ.walls (Localize.tolerance N b) k) d C g)
    (c₂ : Color.Good (Localize.protect σ.walls (Localize.tolerance N b) k) d C h)
    (l : d*C 1≤band N/8) (e : k≤b) (c : σ.Protected Set.univ)
include c₁ c₂ l e c

theorem distinguished [Nonempty ι]
    (v : ∀i, i≠∅ → Equivalent (plots g i) (plots h i))
    (hs : s.vector∈σ.directions) (ht : 0≤t) :
    Outside (tube σ.walls (first σ) (σ.reserved:Set ι) s t)
      (push (s.change (-t)) ∘ P.perm) (push (s.change (-t)) ∘ Q.perm) := by
  intro z p hz q
  let y := (s.change (-t)).symm z
  have a : P.perm p y ≠ Q.perm p y := fun b => hz (congrArg (s.change (-t)) b)
  have r : d*C 1≤1/4 := by linarith [(spaced N).small]
  have b : project y ∉ Localize.protect σ.walls (Localize.tolerance N b) k :=
    fun e => a (equality c₁ c₂ r (v _ Set.univ_nonempty.ne_empty) e p)
  have i : Sheet.color (Sheet.index (first σ) y)=∅ :=
    by_contra (fun t => a (P.same Q p y (v _ t)))
  exact tube_at e c b i ((near (U:=P) c₁ r q _).trans l) hs ht

theorem strip {i : ι} (hi : i∈R) (u : Preserves L R)
    (v : ∀w, i∉w → Equivalent (plots g w) (plots h w)) :
    Outside (beyond (first σ) i (band N/4)) (push L ∘ P.perm) (push L ∘ Q.perm) := by
  intro z t hz p
  let y := L.symm z
  have a : P.perm t y ≠ Q.perm t y := fun b => hz (congrArg L b)
  have r : d*C 1≤1/4 := by linarith [(spaced N).small]
  have b : project y ∉ Localize.protect σ.walls (Localize.tolerance N b) k :=
    fun e => a (equality c₁ c₂ r (v ∅ (Set.notMem_empty _)) e t)
  have j : ¬Sheet.inside (first σ) i y := fun h => a (P.strip Q _ v _ _ h)
  exact outside c e b j ((near (U:=P) c₁ r p _).trans l) u hi


end HaefligerThurston.Fourier.Slot
