import FourierVerticalRoom
/-!
# Images of genuine compact tracks under the sheet and actor action
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

namespace Actor
variable {v : Fin (m+1)→Point r} {w : Fin (m+1)→Point n}
    (u : Actor a X Y r) (i : I)

open Graph

def forward (t : Point r) (z : Space ι) := u.g i t (Sheet.change X.anchor Y.anchor z)

lemma forward_probe (t : Point r) (z : Space ι) : u.forward i t (u.probe i t z)=z := by
  rw [forward,probe,Sheet.composite,Sheet.identity,Equiv.apply_symm_apply]

lemma probe_forward (t : Point r) (z : Space ι) : u.probe i t (u.forward i t z)=z := by
  rw [probe,forward,Equiv.symm_apply_apply,Sheet.composite,Sheet.identity]

lemma forward_deep {z : Space ι} (h : Deep X δ z) (e : 0≤δ) (t : Point r) :
    Deep Y δ (u.forward i t z) := h.travel e u.link (u.margin i t _)

lemma forward_in (t : Point r) : Set.MapsTo (u.forward i t) X.room.total Y.room.total :=
  fun _ e => Deep.room_iff.mpr (u.forward_deep _ (Deep.room_iff.mp e) le_rfl t)

def track (K : Set (Space ι)) :=
  (fun p : Point r × Space ι => u.forward i p.1 p.2) '' (Set.univ ×ˢ K)

lemma track_compact {K : Set (Space ι)} (h : IsCompact K) (e : K⊆X.room.total) :
    IsCompact (u.track i K) := by
  have a : IsCompact (Set.univ : Set (Point r)) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp (AffinePlot.compact r))
  apply (a.prod h).image_of_continuousOn
  have b : ContinuousOn (fun p : Point r × Space ι => (p.1,Sheet.change X.anchor Y.anchor p.2))
      (Set.univ ×ˢ K) :=
    continuous_fst.continuousOn.prodMk (u.link.continuous.comp continuous_snd.continuousOn
      (fun _ k => e k.2))
  exact (u.varying i).comp_continuousOn b

lemma track_inside {K : Set (Space ι)} (e : K⊆X.room.total) :
    u.track i K ⊆ Y.room.total := by
  rintro _ ⟨⟨t,z⟩,b,rfl⟩
  exact u.forward_in i t (e b.2)

lemma track_iff {K : Set (Space ι)} {z : Space ι} :
    z∉u.track i K ↔ ∀ t, u.probe i t z ∉ K := by
  constructor
  · intro e t h
    exact e ⟨(t,u.probe i t z),⟨trivial,h⟩,u.forward_probe _ _ _⟩
  rintro e ⟨⟨t,x⟩,h,rfl⟩
  apply e t
  dsimp only
  rw [probe_forward]
  exact h.2

variable [Nonempty ι]
lemma execute_marked (hf : Fits X f) (hg : Fits X g) (e : Marked X.room.total f g)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    Marked Y.room.total (u.execute i hf v w) (u.execute i hg v w) := by
  obtain ⟨K,b,h,a⟩ := e
  exact ⟨_,u.track_compact i b h,u.track_inside i h,fun z p =>
    u.followed i hf hg (fun t => a _ ((u.track_iff i).mp p t))⟩

end Actor

end HaefligerThurston.Fourier.Vertical
