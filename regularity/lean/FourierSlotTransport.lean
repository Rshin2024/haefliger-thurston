import FourierSlotActor
/-!
# Coordinate changes commute strictly with compression and transport the same displacement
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
open ThinArray ThinArray.Slit
variable {I κ : Type} {N j : ℕ} {D : Localize.Gate ι N b}
    {w : (ι→ℤ)→κ} {a : ι→ℝ} {F : Palette ι κ (Fin (n+1))}
    {M : Localize.Markers ι N} {z : Space ι} {v : Deck ι}
    {E : Set (Graph.Ω ι)}

variable {L : Space ι ≃L[ℝ] Space ι} {R : Set ι} {u : Space ι}
    {P : Wrapped a w d B F}

variable {η σ : Localize.Label ι N} {t : ℝ}

omit [Fintype ι] in
lemma Preserves.forward (h : Preserves L R) (i : ι) (hi : i∈R) (x : Space ι) :
    L x i=x i := (h.coord i hi _).symm.trans (congrArg (fun v : Space ι => v i)
      (L.symm_apply_apply x))

omit [Fintype ι] in
lemma Preserves.fixed (h : Preserves L R) (h₀ : ∀i∉R, u i=0) : L u=u :=
  (congrArg L (h.along _ h₀).symm).trans (L.apply_symm_apply _)

omit [Fintype ι] in
lemma Preserves.reverse (h : Preserves L R) : Preserves L.symm R :=
  ⟨h.forward,fun _ hv => h.fixed hv⟩

omit [Fintype ι] in
lemma deck_support {a b : ι→ℝ} (h : ∀i∉R,a i=b i)
    (x : Space ι) : ∀i∉R, (Sheet.change a b x-x) i=0 :=
  fun i hi => Sheet.on_reserved _ i (h i hi)

omit [Fintype ι] in
lemma deck_only {a b : ι→ℝ} (h : ∀i∉R,a i=b i)
    {x y : Space ι} (e : ∀i∈R,x i=y i) :
    Sheet.change a b x-x=Sheet.change a b y-y := by
  ext i
  by_cases l : i∈R
  · rw [PiLp.sub_apply,PiLp.sub_apply,Sheet.change_coord,Sheet.change_coord,
      Sheet.index,Sheet.index,Sheet.index,Sheet.index,e i l]
  rw [deck_support h _ i l,deck_support h _ i l]

omit [Fintype ι] in
lemma Preserves.deck (h : Preserves L R) {a b : ι→ℝ} (e : ∀i∉R,a i=b i)
    (x : Space ι) : L (Sheet.change a b x)=Sheet.change a b (L x) := by
  have c := h.fixed (deck_support e x)
  rw [map_sub,deck_only e (x:=x) (y:=L x) (fun i hi => (h.forward i hi x).symm)] at c
  exact sub_left_inj.mp c

omit [Fintype ι] in
lemma displace (L : Space ι ≃L[ℝ] Space ι) (g : Equiv.Perm (Space ι)) (p : Space ι) :
    push L g p-p=L (g (L.symm p)-L.symm p) := by
  rw [push_apply,map_sub,ContinuousLinearEquiv.apply_symm_apply]

theorem transfer {a b : ι→ℝ} {x : Wrapped a w d A F} {y : Wrapped b w δ B F}
    (h : Preserves L R) (e : ∀i∉R,a i=b i)
    (t : Point n) (p : Space ι) :
    push L (y.perm t) (Sheet.change a b p)-Sheet.change a b p =
      push L (x.perm t) p-p := by
  rw [displace,displace,h.reverse.deck e,x.change y]

theorem inherited {x : Wrapped (first σ) w d A F} {y : Wrapped (first η) w δ B F}
    {v : Axis ι} (h : σ.Edge η) (g : v.vector∈σ.directions) (s : ℝ)
    (t : Point n) (p : Space ι) :
    push (v.change s) (y.perm t) (Sheet.change (first σ) (first η) p)-
        Sheet.change (first σ) (first η) p =
      push (v.change s) (x.perm t) p-p :=
  transfer (x:=x) (y:=y) (v.protects g s)
    (fun i e => congrArg (Graph.center N) (h.fixed i e).symm) _ _


end HaefligerThurston.Fourier.Slot
