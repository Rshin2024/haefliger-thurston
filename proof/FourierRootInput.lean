import FourierRootNormalize
/-!
# Exact normalized readings on ordinary placed cycles and on simultaneous rows
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open Placement.Linear (ordinary linearMap)
open Placement.Linear.Model (gen red)
variable {v : Fin (n+1)→Pieces ι} {L : Space ι ≃L[ℝ] Space ι}


abbrev Euclidean (ι : Type) [Fintype ι] := Rapid.Diff (Space ι)

def recover (ι : Type) [Fintype ι] : Bar (Actual ι) →+ Bar (Euclidean ι) :=
  Stairs.send (Stairs.undo (Tower.Light.inclusion ι))

def lift (n : ℕ) : Bar (Euclidean ι) →+ (ordinary (Space ι)).A :=
  (ordinary (Space ι)).clean.comp
    (((ordinary (Space ι)).insert n).toAddMonoidHom.comp (Stairs.liftBar n))

def onInput (L : Space ι≃L[ℝ]Space ι) (n : ℕ) : Bar (Actual ι) →+ Slot.Develop.chains ι :=
  (readAt L).comp ((lift n).comp (recover ι))

lemma tuple_lift (L : Space ι≃L[ℝ]Space ι) (h : Close (tuples v)) (hn : 0<n) :
    readBar L (bar (Tower.Light.inclusion ι ∘ v)) =
      onInput L n (bar (Tower.Light.inclusion ι ∘ v)) := by
  rw [tuple L h,onInput,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,recover,
    send_inverse _ (Tower.Light.inclusion ι) (undo_on _ (Tower.Light.injective ι))]
  change _=readAt L (reduced (Stairs.liftBar n (bar (tuples v))))
  rw [lift_close h,readAt_normal _ _ hn]

theorem placed_cycle (L : Space ι≃L[ℝ]Space ι) (hn : 0<n)
    {z : Bar (Actual ι)} (e : PlacedCycle (Tower.Light.inclusion ι) n r A W T z) :
    readBar L z=onInput L n z := by
  obtain ⟨_,t,h⟩ := e.count
  have q := e.small
  clear e t
  induction h with
  | zero => simp
  | @atom v h =>
    obtain ⟨z,a,rfl⟩ := h
    exact tuple_lift L (fun i j =>
      ((Rapid.gauge_mono _ (le_max_right _ _)).trans (a.1.2.2 i j)).trans q) hn
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | le _ _ ih => exact ih

theorem from_pieces (L : Space ι≃L[ℝ]Space ι) (hn : 0<n)
    {S : Set (Pieces ι)} {z : Normal (Pieces ι)}
    (e : Terms (Tower.Light.simplex S n) m z) (b : ∀ g∈S, Rapid.gauge g.val 1≤1/4) :
    readBar L ((translations _).q (induced (Tower.Light.inclusion ι) z)) =
      onInput L n ((translations _).q (induced (Tower.Light.inclusion ι) z)) := by
  let f := (translations _).q.comp (induced (Tower.Light.inclusion ι))
  let Δ := (readBar L).comp f - (onInput L n).comp f
  have q : z∈Δ.ker := by
    apply e.mem
    rintro _ ⟨l,u,p,rfl⟩
    obtain ⟨w,rfl⟩ := vector_of_length l u
    have h : Close (tuples w) := fun i j => b (w i * (w j)⁻¹)
      (p (w i) (List.mem_ofFn.mpr ⟨i,rfl⟩) (w j) (List.mem_ofFn.mpr ⟨j,rfl⟩))
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,sub_eq_zero]
    change readBar L ((translations _).q (induced _ _))=onInput L n ((translations _).q (induced _ _))
    rw [induced_simplex,List.map_ofFn]
    exact tuple_lift L h hn
  exact sub_eq_zero.mp (AddMonoidHom.mem_ker.mp q)

theorem family_input {l : ℕ→ℕ} {S : ℕ→Set (Pieces ι)} {z : ℕ→Normal (Pieces ι)}
    (e : Tower.Light.FamilyInput l S n m z) (hn : 0<n) :
    ∀ᶠ i in atTop, ∀ L, readBar L ((translations _).q (Tower.Light.original z i)) =
      onInput L n ((translations _).q (Tower.Light.original z i)) := by
  have h : Tendsto (fun i => exp (-1*(l i:ℝ))) atTop (𝓝 0) := by
    simp only [neg_mul,one_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp e.levels)
  filter_upwards [e.norms 1 1 zero_lt_one,h.eventually_le_const (by norm_num : (0:ℝ)<1/4)]
    with i g t
  exact fun L => from_pieces L hn (e.terms i) (fun x hx => (g x hx).trans t)


end HaefligerThurston.Fourier.Root
