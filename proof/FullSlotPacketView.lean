import FullSlotOutputResult
import PathsFramePairs
import FourierVerticalRaw

/-!
# A vertical stage seeing a packet at its original chart resolution

The vertical stage may use narrower collars than the packets.
Every retained wall has exactly its original physical location.
No relation between the magnitudes of two compression weights is
assumed beyond the witness in the spectral compression.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m N b : ℕ}

structure View (X : Stage ι I) (K : I → Slot.Chart ι N b) : Prop where
  start : ∀ i, first (K i).label = X.anchor
  reserve : ∀ i, ((K i).label.reserved:Set ι) = X.reserved
  wall : ∀ i j k, (j,k) ∈ X.tag.walls → ∃ l, (j,l) ∈ (K i).label.walls ∧
    Graph.center X.N k = Graph.center N l
  collar : band X.N ≤ band N
  axis : ∀ i, (K i).axis.vector ∈ X.axes i

namespace View

variable {X : Stage ι I} {K : I → Slot.Chart ι N b} (H : View X K)
  {a : Weight I} {W : Witness a} {C : Spectral.Compression W K}
  {s : I → ℝ} {A : ℕ → ℝ} {P Q : I → Sheets.Paint ι n}

def direction : X.allowed :=
  let d : assignment I X.tag := {
    axis i := (K i).axis
    fixed := fun i j h => X.passive _ _ (H.axis i) j h }
  ⟨d,H.axis⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma zone (W : Witness a) (i : I) :
    Slot.Reading.zone K W i ⊆ Slot.Boxes.source W X.tag H.direction.val i := by
  intro z h
  obtain ⟨h₁,h₂,u,v⟩ := h
  refine ⟨h₁,h₂,?_,?_⟩
  · intro j hj
    have e := u j (by rw [H.reserve];exact hj)
    rw [H.start,Stage.anchor] at e
    exact ⟨by linarith [e.1,H.collar],by linarith [e.2,H.collar]⟩
  intro w hw hj l
  obtain ⟨k,hk,he⟩ := H.wall i _ _ hw
  have hr : w.1 ∈ ((K i).label.reserved:Set ι) := by rw [H.reserve];exact hj
  rw [he]
  exact (div_le_div_of_nonneg_right H.collar (by norm_num)).trans (v _ hk hr l)

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma seam (i : I) :
    Slot.reserved X.tag.walls X.reserved ⊆ Slot.tests K i := by
  rintro ⟨z,v⟩ ⟨e,h,w,hw,hj,k⟩
  obtain ⟨l,hl,he⟩ := H.wall i _ _ hw
  have hr : w.1 ∈ ((K i).label.reserved:Set ι) := by rw [H.reserve];exact hj
  refine ⟨e,?_,_,hl,hr,?_⟩
  · rw [H.reserve]
    exact h
  rw [he] at k
  exact Localize.collar_mono (div_le_div_of_nonneg_right H.collar (by norm_num)) k

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma raw (x : Spectral.Reading C s A P) : Boxes.Raw X.tag W (Spectral.expanded C x.source) where
  finite := x.array.finite
  rapid := x.array.rapid
  seam := by
    obtain ⟨r,hr,e⟩ := x.array.seam
    exact ⟨r,hr,e.mono (fun i hi t z v hz => hi t z v (H.seam i hz))⟩

def entry (x : Spectral.Reading C s A P) : X.Entry a n where
  germ := Boxes.label X.covers (H.raw x)
  slot := x.array.plot
  rep := Boxes.based X.covers (H.raw x)
  allowed i z y h := by
    obtain ⟨v,rfl,hv⟩ := Boxes.seen (Boxes.included h)
    exact x.seams _ _ _ (H.seam _ hv)

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma patched (x : Spectral.Reading C s A P) (i : I) :
    Patched X (band N/4) (x.array.plot i) := by
  intro j hj z h l
  obtain ⟨k,hk,b⟩ := h
  obtain ⟨o,ho,e⟩ := H.wall i j k hk
  rw [e] at b
  refine x.seams i z _ ⟨along_lattice _ _,?_,(j,o),ho,?_,b⟩
  · intro y hy
    apply along_ne
    rintro rfl
    apply hy
    rw [H.reserve]
    exact hj
  rw [H.reserve]
  exact hj

end View
end HaefligerThurston.Fourier.Vertical
