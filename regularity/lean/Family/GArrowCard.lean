import FiniteDirect.GermFiber
import FiniteDirect.GermSheets
import Mathlib.SetTheory.Cardinal.Order

/-! # Coding continuous maps to the space of germs of local diffeomorphisms

Record the source on a dense sequence. On each basic open record whether
one sheet suffices and sample its chosen representative on a dense sequence
in the model space. Agreement of samples determines the germ on every common open
domain. No separation assumption on the germ space is needed.
-/
noncomputable section
namespace HTFamily.Reverse
open FiniteOrderTools.FiniteGerms Cardinal Filter
open scoped Topology

variable {n : ℕ}

private def modelBit (z : Model n) (q : Fin n × ℚ) : Bool :=
  decide (z q.1 < (q.2 : ℝ))

private lemma modelBit_ext {x y : Model n} (h : ∀ q, modelBit x q = modelBit y q) :
    x = y := by
  apply PiLp.ext
  intro i
  have e (q : ℚ) : x i < q ↔ y i < q := by
    simpa [modelBit] using h (i,q)
  change x i = y i
  rcases lt_trichotomy (x i) (y i) with hlt|heq|hgt
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact (h₂.not_ge ((e q).mp h₁).le).elim
  · exact heq
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hgt
    exact (h₂.not_ge ((e q).mpr h₁).le).elim

variable [FiniteDirect.Regularity]

private lemma modelChart_ext {f g : Chart (Model n)} {d : ℕ → Model n}
    (hd : DenseRange d) (he : ∀ i, f.map (d i) = g.map (d i))
    {x y : Model n} (hx : x ∈ f.map.source) (hy : y ∈ g.map.source)
    (eq : x = y) : germ f x hx = germ g y hy := by
  subst y
  apply germ_eq.mpr
  refine ⟨rfl,?_⟩
  filter_upwards [f.map.open_source.mem_nhds hx,g.map.open_source.mem_nhds hy]
    with z hz hz'
  have h₁ := f.map.continuousOn.continuousAt (f.map.open_source.mem_nhds hz)
  have h₂ := g.map.continuousOn.continuousAt (g.map.open_source.mem_nhds hz')
  by_contra hne
  have hn : {t | f.map t ≠ g.map t} ∈ 𝓝 z := (h₁.ne_iff_eventually_ne h₂).mp hne
  obtain ⟨i,hn'⟩ := hd.mem_nhds hn
  exact hn' (he i)

private abbrev TestPos (n : ℕ) := ℕ × Fin n × ℚ

/-- An arbitrary second countable source has at most continuum many continuous
maps to the étale space of germs over a Euclidean space. -/
theorem arrow_card (n : ℕ) (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    #(C(X, Arrow (Model n))) ≤ #(ℕ → Bool) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine mk_le_of_injective (f := fun _ : C(X, Arrow (Model n)) => fun _ : ℕ => false) ?_
    intro F G _
    ext x
    exact isEmptyElim x
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis X
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (Model n)
  let localOn (F : C(X, Arrow (Model n))) (i : ℕ) (f : Chart (Model n)) :=
    ∀ x ∈ b i, ∃ h : src (F x) ∈ f.map.source, F x = germ f (src (F x)) h
  let good (F : C(X, Arrow (Model n))) (i : ℕ) := ∃ f, localOn F i f
  let repOn (F : C(X, Arrow (Model n))) (i : ℕ) :=
    if h : good F i then h.choose else Chart.unit (Model n)
  have represents (F : C(X, Arrow (Model n))) (i : ℕ) (h : good F i) :
      localOn F i (repOn F i) := by
    rw [show repOn F i = h.choose from dite_eq_left h]
    exact h.choose_spec
  have cover (F : C(X, Arrow (Model n))) (x : X) : ∃ i, x ∈ b i ∧ good F i := by
    obtain ⟨f,hf⟩ := (continuous_iff_local_sheet.mp F.continuous).2 x
    obtain ⟨U,⟨i,rfl⟩,hx,hu⟩ := hb.mem_nhds_iff.mp hf
    exact ⟨i,hx,f,fun _ h => hu h⟩
  let bits (F : C(X, Arrow (Model n))) : TestPos n ⊕ (ℕ × Option (TestPos n)) → Bool
    | .inl (m,q) => modelBit (src (F (s m))) q
    | .inr (i,none) => decide (good F i)
    | .inr (i,some (m,q)) => modelBit ((repOn F i).map (d m)) q
  let _ : Nonempty (TestPos n ⊕ (ℕ × Option (TestPos n))) := ⟨.inr (0,none)⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (TestPos n ⊕ (ℕ × Option (TestPos n)))
  refine mk_le_of_injective (f := fun F => bits F ∘ e) ?_
  intro F G h
  have same (j) : bits F j = bits G j := by
    obtain ⟨m,rfl⟩ := he j
    exact congrFun h m
  have hsrc : src ∘ F = src ∘ G := by
    apply hs.equalizer (continuous_src.comp F.continuous) (continuous_src.comp G.continuous)
    funext m
    exact modelBit_ext fun q => same (.inl (m,q))
  apply ContinuousMap.ext
  intro x
  obtain ⟨i,hx,hi⟩ := cover F x
  have hi' : good G i := by
    have eq : decide (good F i) = decide (good G i) := same (.inr (i,none))
    simpa [hi] using eq
  obtain ⟨hf,ef⟩ := represents F i hi x hx
  obtain ⟨hg,eg⟩ := represents G i hi' x hx
  apply ef.trans
  refine Eq.trans ?_ eg.symm
  exact modelChart_ext hd (fun m => modelBit_ext fun q => same (.inr (i,some (m,q))))
    hf hg (congrFun hsrc x)

end HTFamily.Reverse
