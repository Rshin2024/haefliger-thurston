import FourierVerticalTail
/-!
# The developed array is rapid and the moved array has a common positive periodicity margin
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {F G : Map ι I n} {W : Witness a}

variable [DecidableEq ι] [Nonempty ι]
namespace Actor
variable (u : Actor a X Y r) (x : X.Entry a n)

lemma source : Vanishes a (fun i => (x.slot i).val) := rapid (X:=X) (x:=x.germ) x.rep

lemma guarded : Guard X (fun i => (x.slot i).val) := guard (X:=X) (x:=x.germ) x.rep

def revised (i : I) := changePlot u.link (show Fits X (x.slot i) from x.allowed i)

lemma equation :
    ∀ᶠ i in cofinite, ∀ t z, (u.revised x i).val t z-z =
      (x.slot i).val t (Graph.Sheet.change Y.anchor X.anchor z)-Graph.Sheet.change Y.anchor X.anchor z := by
  filter_upwards [(source x).small X.gap_pos] with i w
  have h : Fits X (x.slot i) := x.allowed i
  exact (developed u.link h).small u.link h h.patch w

lemma revised_rapid : Vanishes a (fun i => (u.revised x i).val) := by
  obtain ⟨w,k⟩ := source x
  obtain ⟨ε,he,e⟩ := guarded x
  refine ⟨w,?_⟩
  have b := (choice u.link n).rapid k (e.mono (fun _ h t => (h t).mono
    (by linarith [slack_bound X,slack_pos X])))
  apply b.congr
  filter_upwards [u.equation x] with i h
  exact funext fun t => funext fun z => (h t z).symm

def output (v : Fin (n+1)→Point r) : Map ι I n :=
  fun i => u.combine i v (u.revised x i)

lemma output_guard (v : Fin (n+1)→Point r) : Guard Y (u.output x v) := by
  obtain ⟨ε,he,e⟩ := guarded x
  refine ⟨ε,he,?_⟩
  filter_upwards [u.equation x,e] with i h b
  intro t j hj z c l
  let p := (u.g i (AffinePlot.last r)).symm z
  have k : ∀ j'∉Y.reserved, along j l j'=0 :=
    fun j' r => along_ne (fun d : j'=j => r (d.symm ▸ hj)) _
  have q : hit X j (X.gap+ε) p :=
    ((c.left u.link).move (u.inverse_margin i (AffinePlot.last r) z j hj)).mono (by linarith)
  have d := b t j (u.link.reserve hj) _ (q.change Y) l
  have w : (u.revised x i).val t (p+along j l)=(u.revised x i).val t p+along j l := by
    have a := h t (p+along j l)
    rw [change_along] at a
    dsimp only at d
    rw [d,←h,sub_eq_iff_eq_add,←add_assoc,sub_add_cancel] at a
    exact a
  change u.g i (bary v t) ((u.revised x i).val t
    ((u.g i (AffinePlot.last r)).symm (z+along j l)))-(z+along j l) =
      u.g i (bary v t) ((u.revised x i).val t p)-z
  rw [u.inverse_deck i _ (along_lattice j l) k]
  change u.g i _ ((u.revised x i).val t (p+along j l))-(z+along j l)=_
  rw [w,u.deck i _ _ _ (along_lattice _ _) k,add_sub_add_right_eq_sub]

end Actor

end HaefligerThurston.Fourier.Vertical
