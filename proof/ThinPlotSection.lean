import ThinPlotGerm

/-!
# An integral smooth section of the tail bar model

Normalization kills consecutive repetitions before realizing the
tuples as smooth plots. The projection back to discrete tail chains
is exact. The boundary identity uses one common finite discard.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Filter AffinePlot Refinement Tail

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : Weight I} {n p : ℕ}

def realize (n : ℕ) : Bar (tails a D P) →+ Chains a D P n :=
  Bar.lift (fun l => modelRaw n (Stairs.sectionRaw _ (n+1) (Tuples.word l)))
    (by rw [Stairs.section_nil,modelRaw,Stairs.render_zero _ (by simp)])
    (fun l h => by rw [Stairs.section_degenerate _ (Tuples.degenerate_word h),map_zero])
    (fun l g => by rw [← Tuples.reindex_word,← Stairs.section_natural,modelRaw_translate])

lemma realize_gen (n : ℕ) (l : List (tails a D P)) :
    realize n (Bar.gen l) = modelRaw n (Stairs.sectionRaw _ (n+1) (Tuples.word l)) :=
  Bar.lift_gen _ _ _ _ l

lemma realize_raw (n : ℕ) (u : Tuples.Raw (tails a D P)) :
    realize n (Bar.raw _ u) = modelRaw n (Stairs.sectionRaw _ (n+1) u) := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l => exact realize_gen _ _

lemma diff_raw {G : Type} [Group G] (u : Tuples.Raw G) :
    Bar.diff _ (Bar.raw _ u) = Bar.raw _ (Tuples.boundary _ u) := rfl

theorem realize_boundary (n : ℕ) (z : Bar (tails a D P)) :
    remainder n (boundary n (realize (n+1) z)) =
      remainder n (realize n (Bar.diff _ z)) := by
  obtain ⟨u,rfl⟩ := Bar.raw_surj _ z
  rw [realize_raw,diff_raw,realize_raw,modelRaw_boundary,Stairs.section_boundary]

theorem read_realize {z : Bar (tails a D P)} (h : z ∈ Bar.grade _ n) :
    read n (realize n z) = z := by
  apply eq_of_span (f:=(read n).toAddMonoidHom.comp (realize n))
    (g:=AddMonoidHom.id _) _ h
  rintro _ ⟨l,hl,rfl⟩
  change read n (realize n (Bar.gen l)) = Bar.gen l
  rw [realize_gen,modelRaw_read (Stairs.section_grade _ _ hl)]
  exact congrArg (Bar.proj _) (Stairs.section_q hl.le)

theorem lift_cycle {z : Bar (tails a D P)} (hz : z ∈ Bar.grade _ (n+1))
    (hd : Bar.diff _ z = 0) :
    ∃ v : Chains a D P (n+1), boundary n v = 0 ∧ read (n+1) v = z := by
  have h := realize_boundary n z
  rw [hd,map_zero] at h
  obtain ⟨s,hs⟩ := (remainder_eq.mp h).exists
  exact ⟨chop s (n+1) (realize (n+1) z),by rw [chop_boundary,hs,map_zero],
    by rw [read_chop,read_realize hz]⟩

theorem vanishes_of_simultaneous
    (h : ∀ n : ℕ, 0 < n → n < p → CategoryTheory.Limits.IsZero
      ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) n)) :
    Bar.Vanishes (tails a D P) p := by
  rintro (_|n) hn hp z hz hd
  · exact False.elim (Nat.lt_irrefl _ hn)
  obtain ⟨v,hv,he⟩ := lift_cycle hz hd
  obtain ⟨u,hu⟩ := homology_iff_fill.mp (h _ hn hp) v hv
  exact ⟨_,read_grade u,by rw [read_boundary,hu,he]⟩

end HaefligerThurston.ThinArray
