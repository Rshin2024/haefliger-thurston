import AffinePlotOrderedPrism
import ShiftCompression

/-!
# Conjugation by a compact smooth isotopy

Multiply the plotted family on the left by the isotopy. This operation
commutes with a constant right translation of the input family. At
the terminal time, last-vertex normalization gives conjugation.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Set Finsupp Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
  {g : Diff E} {p : ℝ → Diff E} {r : ℝ}

lemma admits_product {a b : Point n → Diff E} (ha : Admits a) (hb : Admits b) :
    Admits (fun t => a t * b t) := by
  obtain ⟨f,hf,h⟩ := ha
  obtain ⟨u,hu,k⟩ := hb
  exact ⟨_,hf.mul hu,fun t => congrArg₂ (· * ·) (h t) (k t)⟩

def transport (g : Diff E) (σ : Plot E n) :=
  Plot.normalize _ (admits_product (Admits.constant g) σ.smooth)

lemma transport_apply (g : Diff E) (σ : Plot E n) (t : Point n) :
    (transport g σ).val t = g * σ.val t * g⁻¹ := by
  change g * σ.val t * (g * σ.val (AffinePlot.last n))⁻¹ = _
  rw [σ.based,mul_one]

lemma transport_face (g : Diff E) (σ : Plot E (n+1)) (i : Fin (n+2)) :
    (transport g σ).face i = transport g (σ.face i) := by
  apply Plot.ext
  intro t
  rw [Plot.face,Plot.pull_apply,transport_apply,transport_apply,transport_apply,
    Plot.face,Plot.pull_apply,mul_inv_rev,mul_inv_rev,inv_inv]
  group

def push (g : Diff E) (n : ℕ) : Chain E n →ₗ[ℤ] Chain E n :=
  linearCombination ℤ (fun σ => atom (transport g σ))

lemma push_atom (g : Diff E) (σ : Plot E n) :
    push g n (atom σ) = atom (transport g σ) := by
  rw [push,atom,linearCombination_single,one_smul]

theorem push_boundary (g : Diff E) (v : Chain E (n+1)) :
    differential n (push g (n+1) v) = push g n (differential n v) := by
  apply on_support ((differential n).comp (push g (n+1))) ((push g n).comp (differential n)) v
  intro σ _
  change differential _ (push _ _ (atom σ)) = push _ _ (differential _ (atom σ))
  rw [push_atom,differential_atom,differential_atom]
  simp only [map_sum,map_zsmul,push_atom,transport_face]

variable (h : Shifts.Isotopy g p r)

lemma track_admits (v : Fin (m+1) → Mark n) (h : Shifts.Isotopy g p r) :
    Admits (fun t => p (time v t)) := by
  have hp : Regular Set.univ p :=
    ⟨r,Set.univ,isOpen_univ,Subset.rfl,fun s _ => h.inside s,fun _ _ => h.forward.contDiffAt⟩
  exact ⟨_,hp.precomp (stamp v).contDiff (fun _ _ => Set.mem_univ _),fun _ => rfl⟩

def track (h : Shifts.Isotopy g p r) (σ : Plot E n) (v : Fin (m+1) → Mark n) :=
  Plot.normalize _ (admits_product (track_admits v h) (σ.smooth.pull (base v)))

lemma track_face (σ : Plot E n) (v : Fin (m+2) → Mark n) (i : Fin (m+2)) :
    (track h σ v).face i = track h σ (fun j => v (i.succAbove j)) := by
  rw [Plot.face,track,track,Plot.normalize_pull]
  apply (Plot.normalize_eq _ _).mpr
  refine ⟨1,?_⟩
  intro t
  change p (time v _) * σ.val (point v _) = _ * 1
  rw [mul_one,time_face,point_face]
  rfl

lemma track_side (σ : Plot E (n+1)) (i : Fin (n+2)) (v : Fin (m+1) → Mark n) :
    track h (σ.face i) v = track h σ (liftFace i ∘ v) := by
  rw [track,track]
  apply (Plot.normalize_eq _ _).mpr
  refine ⟨(σ.val (facePoints i (Fin.last n)))⁻¹,?_⟩
  intro t
  change p (time v t) * (σ.face i).val (point v t) =
    p (time (liftFace i ∘ v) t) * σ.val (point (liftFace i ∘ v) t) * _
  rw [Plot.face,Plot.pull_apply,lifted_point,lifted_time,mul_assoc]

lemma track_high (σ : Plot E n) : track h σ high = transport g σ := by
  rw [track,transport,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  change p (time high t) * σ.val (point high t) = g * σ.val t * 1
  rw [time_high,point_high,h.finish _ le_rfl,mul_one]

lemma track_low (σ : Plot E n) : track h σ low = σ := by
  apply Eq.trans _ σ.normalized
  rw [track,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  change p (time low t) * σ.val (point low t) = σ.val t * 1
  rw [time_low,point_low,h.start _ le_rfl,mul_one,one_mul]

end HaefligerThurston.AffinePlot.Stairs
