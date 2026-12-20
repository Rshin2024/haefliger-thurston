import FourierSlotChart
/-!
# Fixed collar neighborhoods after a compression preserving the reserved coordinates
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


def reserved (M : Localize.Markers ι N) (R : Set ι) : Set (Space ι × Space ι) :=
  {q | q.2∈Prefix.Phase.Lattice (Prefix.Phase.standard ι) ∧ (∀ i∉R, q.2 i=0) ∧
    ∃ y∈M, y.1∈R ∧ project q.1∈collarAt y.1 (Graph.center N y.2) (band N/4)}

structure Preserves (L : Space ι ≃L[ℝ] Space ι) (R : Set ι) : Prop where
  coord : ∀ i∈R, ∀ z, L.symm z i=z i
  along : ∀ v, (∀ i∉R, v i=0) → L.symm v=v

lemma Preserves.look (h : Preserves L R) (e : (z,u)∈reserved M R) :
    (L.symm z,u)∈seams M := by
  obtain ⟨p,_,t,g,f,b⟩ := e
  refine ⟨p,t,g,?_⟩
  change Graph.collar _ _ (circle (L.symm z t.1))
  rw [h.coord _ f]
  exact b

lemma Preserves.collar (h : Preserves L R) (e : (z,u)∈reserved M R) (l : k≤b)
    {q : Space ι} (hq : ‖q-z‖≤band N/4) :
    project (L.symm q) ∈ Localize.protect M (Localize.tolerance N b) k := by
  obtain ⟨_,_,t,g,f,a⟩ := e
  refine ⟨t,g,?_⟩
  change Graph.collar _ _ (circle (L.symm q t.1))
  rw [h.coord _ f]
  exact Localize.collar_mono (by linarith [Localize.margin_ge (p:=N) l] :
    band N/4+band N/4≤_) (Edge.move a hq)

lemma shift (h : Preserves L R) (e : (z,u)∈reserved M R) (l : k≤b)
    (g : Color.Good (Localize.protect M (Localize.tolerance N b) k) d A F)
    (s : d*A 1≤1/4) (t : Point n)
    {q : Space ι} (hq : ‖q-z‖≤band N/4) :
    push L (P.perm t) (q+u)=push L (P.perm t) q+u := by
  rw [push_apply,push_apply,map_add,h.along _ e.2.1,
    periodic (U:=P) g s (h.collar e l hq) t ⟨u,e.1⟩,map_add]
  have hu : L u=u := (congrArg L (h.along _ e.2.1).symm).trans (L.apply_symm_apply _)
  rw [hu]

lemma transport_align {x y : Point n→Equiv.Perm (Space ι)} {p q : Space ι}
    (h : FiniteSlot.Align x y (L.symm p) (L.symm q)) :
    FiniteSlot.Align (push L ∘ x) (push L ∘ y) p q := by
  intro t
  obtain ⟨A,a⟩ := h t
  refine ⟨push L A,?_⟩
  have k : Tendsto (fun z : Point n × Space ι => (z.1,L.symm z.2))
      (𝓝 (t,0)) (𝓝 (t,0)) := by
    simpa using ((continuous_fst.prodMk (L.symm.continuous.comp continuous_snd)).continuousAt
      (x:=(t,(0:Space ι)))).tendsto
  filter_upwards [k.eventually a] with z e
  change L ((x z.1).symm (L.symm (p+z.2))) =
    L (A (L.symm (L ((y z.1).symm (L.symm (q+z.2))))))
  rw [ContinuousLinearEquiv.symm_apply_apply,map_add L.symm,map_add L.symm,e]

lemma aligned (h : Preserves L R) (e : (z,u)∈reserved M R) (l : k≤b)
    (g : Color.Good (Localize.protect M (Localize.tolerance N b) k) d A F)
    (s : d*A 1≤band N/8) :
    FiniteSlot.Align (push L ∘ P.perm) (push L ∘ P.perm) z (z+u) := by
  apply transport_align
  rw [map_add,h.along _ e.2.1]
  exact align (v:=⟨u,e.1⟩) g s l (h.look e)


end HaefligerThurston.Fourier.Slot
