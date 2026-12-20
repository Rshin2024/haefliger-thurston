import FourierEdgeResidentFill
/-!
# One common envelope for families of conditional derivative estimates
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {I : Type} {K : ℕ→ℝ}

lemma Through.sup (x : Through K A C δ) (y : Through K B C δ) :
    Through K (A⊔B) C δ := by
  intro r h n hn
  rw [Pi.sup_apply,x _ h _ hn,y _ h _ hn,sup_idem]

lemma Through.refl (K B : ℕ→ℝ) (δ : ℝ) : Through K B B δ :=
  fun _ _ _ _ => rfl

lemma collect (h : Budget K B) {s : I→ℝ} {F : I→ℕ→ℝ}
    (l : Tendsto s cofinite (𝓝 0)) (u : ∀ i, s i≤δ) (a : ∀ i, Through K (F i) B (s i)) :
    ∃ C, NN C ∧ Through K C B δ ∧ ∀ i, F i≤C := by
  have h₀ (n) : ∃ y, 0≤y ∧ (∀ k,δ≤K k → n≤k → y=B n) ∧ ∀ i, F i n≤y := by
    by_cases q : ∃ k, δ≤K k ∧ n≤k
    · obtain ⟨k,hk,en⟩ := q
      exact ⟨_,h.nn _,fun _ _ _ => rfl,fun i => (a i _ ((u i).trans hk) _ en).le⟩
    obtain ⟨M,hM⟩ := ((eventually_cofinite.mp (l.eventually_le_const (h.positive n))).image
      (fun i => F i n)).exists_le
    refine ⟨max (B n) M,(h.nn _).trans (le_max_left ..),
      fun k g e => (q ⟨k,g,e⟩).elim,fun i => ?_⟩
    by_cases e : s i≤K n
    · exact (a i n e n le_rfl).le.trans (le_max_left ..)
    exact (hM _ ⟨i,e,rfl⟩).trans (le_max_right ..)
  choose C nn h f using h₀
  exact ⟨C,nn,fun k g n a => h n k g a,fun i n => f n i⟩

lemma collect_finite {J : Type} (h : Budget K B) {s : I→ℝ} {T : I→Set J} {F : I→J→ℕ→ℝ}
    (l : Tendsto s cofinite (𝓝 0)) (u : ∀ i, s i≤δ)
    (v : ∀ i, (T i).Finite) (a : ∀ i, ∀ j∈T i, Through K (F i j) B (s i)) :
    ∃ C, NN C ∧ Through K C B δ ∧ ∀ i, ∀ j∈T i, F i j≤C := by
  have e (i) : ∃ C, NN C ∧ Through K C B (s i) ∧ ∀ j∈T i, F i j≤C := by
    let : Finite (T i) := (v i).to_subtype
    have q : Tendsto (fun _ : T i => s i) cofinite (𝓝 0) := by
      rw [tendsto_def];exact fun _ _ => Set.toFinite _
    obtain ⟨C,b,p,c⟩ := collect (F:=fun j : T i => F i j.val) h q
      (fun _ => le_rfl) (fun j => a i _ j.property)
    exact ⟨C,b,p,fun j hj => c ⟨j,hj⟩⟩
  choose F' _ h' e' using e
  obtain ⟨C,b,p,v⟩ := collect h l u h'
  exact ⟨C,b,p,fun i j hj => (e' _ _ hj).trans (v i)⟩


end HaefligerThurston.Fourier.Edge
