import FiniteDirect.TransportFamily
import FiniteDirect.JointTriangles
import FiniteCritical.ComponentTriangles
import FiniteCritical.ComponentRelative

/-! # Jointly regular displacement fields on closed simplices -/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.JointOne

open Equiv Metric Set Filter Topology
open scoped ContDiff unitInterval
open FiniteDirect Critical

variable {k m n : ℕ} {u v : Δ k → E n → E n}

theorem field_const {f : E n → E n} (h : ContDiff ℝ order f) :
    LocalJoint order (fun _ : Δ k => f) :=
  fun _ _ => ⟨univ,univ_mem,f ∘ Prod.snd,(h.comp contDiff_snd).contDiffOn,fun _ _ _ => rfl⟩

theorem field_sub (hu : LocalJoint order u) (hv : LocalJoint order v) :
    LocalJoint order (fun t => u t - v t) := by
  intro t x
  obtain ⟨U,hU,F,hF,e⟩ := hu t x
  obtain ⟨V,hV,G,hG,d⟩ := hv t x
  refine ⟨U ∩ V,inter_mem hU hV,F-G,
    (hF.mono inter_subset_left).sub (hG.mono inter_subset_right),?_⟩
  intro s y h
  simp only [Pi.sub_apply,e _ _ h.1,d _ _ h.2]

theorem field_add (hu : LocalJoint order u) (hv : LocalJoint order v) :
    LocalJoint order (fun t => u t + v t) := by
  intro t x
  obtain ⟨U,hU,F,hF,e⟩ := hu t x
  obtain ⟨V,hV,G,hG,d⟩ := hv t x
  refine ⟨U ∩ V,inter_mem hU hV,F+G,
    (hF.mono inter_subset_left).add (hG.mono inter_subset_right),?_⟩
  intro s y h
  simp only [Pi.add_apply,e _ _ h.1,d _ _ h.2]

theorem field_smul (hu : LocalJoint order u)
    (a : Δ k → ℝ) {A : Parameters k → ℝ} (hA : ContDiff ℝ order A)
    (ea : ∀ t, A t.val = a t) :
    LocalJoint order (fun t => a t • u t) := by
  intro t x
  obtain ⟨U,hU,F,hF,e⟩ := hu t x
  refine ⟨U,hU,(A ∘ Prod.fst) • F,(hA.comp contDiff_fst).contDiffOn.smul hF,?_⟩
  intro s y h
  change A s.val • F (s.val,y) = a s • u s y
  rw [ea,e s y h]

theorem field_pull (hu : LocalJoint order u)
    (a : Δ m → Δ k) {A : Parameters m → Parameters k} (hA : ContDiff ℝ order A)
    (ea : ∀ t, A t.val = (a t).val) :
    LocalJoint order (u ∘ a) := by
  intro t x
  obtain ⟨U,hU,F,hF,e⟩ := hu (a t) x
  let P := fun z : Parameters m × E n => (A z.1,z.2)
  have hP : ContDiff ℝ order P := (hA.comp contDiff_fst).prodMk contDiff_snd
  have eq (s : Δ m) (y : E n) : P (s.val,y) = ((a s).val,y) := Prod.ext (ea s) rfl
  refine ⟨P ⁻¹' U,hP.continuous.continuousAt.preimage_mem_nhds
    (show U ∈ 𝓝 (P (t.val,x)) by rwa [eq]),F ∘ P,hF.comp hP.contDiffOn (fun _ hu => hu),?_⟩
  intro s y hs
  change P (s.val,y) ∈ U at hs
  rw [Function.comp_apply,eq]
  rw [eq] at hs
  exact e _ _ hs

theorem simplex_ext {p q : Simplex n k} (s : Δ k)
    (h : ∀ t x, p.val s t x = q.val s t x) : p = q := by
  have he : p.property.perm s = q.property.perm s := funext fun t => Perm.ext (h t)
  apply Subtype.ext
  rw [← p.property.recover s, he, q.property.recover]

abbrev base : Δ 1 := Component.origin 1
abbrev time : Δ 1 ≃ₜ I := Component.clock

def Presents (z : Simplex n k) (u : Δ k → E n → E n) : Prop :=
  ∀ s t x, z.val s t (x + u s x) = x + u t x

def Affine (z : Simplex n 1) (g : Perm (E n)) : Prop :=
  ∀ t x, z.val base t x = x + (time t:ℝ) • (g x - x)

variable {M : Type*} [AddCommGroup M]

open Classical in
def score (f : Simplex n 1 → M) (g : Perm (E n)) : M :=
  if h : ∃ z, Affine z g then f h.choose else 0

theorem score_eq (f : Simplex n 1 → M) {g : Perm (E n)} {z : Simplex n 1}
    (h : Affine z g) : score f g = f z := by
  have he : ∃ z, Affine z g := ⟨z,h⟩
  rw [score,dite_eq_left he]
  exact congrArg f (simplex_ext base (fun t x => (he.choose_spec t x).trans (h t x).symm))

end FiniteTransport.JointOne
