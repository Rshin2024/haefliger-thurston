import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Group

/-!
# Extending an algebraic local homomorphism

The source is a contractible topological group; the target is just a group.
No continuity or measurability of the local or global homomorphism is used.
-/
noncomputable section
open Topology Filter Set unitInterval

namespace HaefligerThurston.Paths

variable {X : Type} [TopologicalSpace X]

theorem propagate [PreconnectedSpace X] {P : X → Prop} (x : X) (hx : P x)
    (h : ∀ y, ∀ᶠ z in 𝓝 y, P y ↔ P z) : ∀ y, P y := by
  have ho : IsOpen {z | P z} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [h y] with z hz
    exact hz.mp hy
  have hc : IsClosed {z | P z} := by
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [h y] with z hz
    exact fun hp => hy (hz.mpr hp)
  have he := (show IsClopen {z | P z} from ⟨hc,ho⟩).eq_univ ⟨x,hx⟩
  intro y
  show y ∈ {z | P z}
  rw [he];exact mem_univ _

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group E]

structure Small (H E : Type) [Group H] [TopologicalSpace H] [Group E] where
  f : H → E
  U : Set H
  nb : U ∈ 𝓝 (1:H)
  law : ∀ x ∈ U, ∀ y ∈ U, f (x*y) = f x * f y

namespace Small
variable (L : Small H E)

omit [IsTopologicalGroup H] in
lemma one : L.f 1 = 1 := by
  have h1 := mem_of_mem_nhds L.nb
  have h := L.law 1 h1 1 h1
  rw [one_mul] at h
  exact (mul_left_cancel (show L.f 1 * L.f 1 = L.f 1 * 1 by rw [mul_one]; exact h.symm))

def Follows (p : X → H) (v : X → E) (t : X) :=
  ∀ᶠ s in 𝓝 t, v s = L.f (p s * (p t)⁻¹) * v t

omit [IsTopologicalGroup H] in
lemma follows_unique [PreconnectedSpace X] {p : X → H} {v w : X → E}
    (hv : ∀ t, L.Follows p v t) (hw : ∀ t, L.Follows p w t)
    (x : X) (he : v x = w x) : ∀ t, v t = w t := by
  apply propagate (P:=fun t => v t = w t) x he
  intro t
  filter_upwards [hv t,hw t] with s h1 h2
  rw [h1,h2,mul_right_inj]

lemma near (p : X → H) (hp : Continuous p) (t : X) :
    ∀ᶠ s in 𝓝 t, p s * (p t)⁻¹ ∈ L.U := by
  have h : Continuous (fun s => p s * (p t)⁻¹) := hp.mul continuous_const
  exact (h.continuousAt (x:=t)).preimage_mem_nhds (by simpa using L.nb)

def reached (p : I → H) (a : I) :=
  ∃ v : I → E, v 0 = 1 ∧ ∀ t ≤ a, L.Follows p v t

omit [IsTopologicalGroup H] in
lemma reached_zero (p : I → H) : L.reached p 0 := by
  refine ⟨fun s => L.f (p s * (p 0)⁻¹), by simp [L.one],?_⟩
  intro t ht
  have h : t = 0 := le_antisymm ht (show 0 ≤ t from t.2.1)
  subst t
  exact Eventually.of_forall (fun s => by simp [L.one])

lemma advance (p : I → H) (hp : Continuous p) (a b : I)
    (e : ∀ t ∈ Icc a b, p t * (p a)⁻¹ ∈ L.U)
    (ha : L.reached p a) : L.reached p b := by
  obtain ⟨v,hv,hh⟩ := ha
  let w := fun s => if s ≤ a then v s else L.f (p s * (p a)⁻¹) * v a
  refine ⟨w,by simp only [w,ite_eq_left (show 0 ≤ a from a.2.1),hv],?_⟩
  intro t ht
  rcases lt_trichotomy t a with h|h|h
  · filter_upwards [Iio_mem_nhds h,hh t h.le] with s hs hvs
    change s < a at hs
    simpa [w,h.le,hs.le] using hvs
  · subst t
    filter_upwards [hh a le_rfl] with s hs
    simp only [w,ite_true,le_refl]
    split
    · exact hs
    · rfl
  · filter_upwards [Ioi_mem_nhds h,L.near p hp t] with s hs hst
    change a < s at hs
    simp only [w,ite_eq_right hs.not_ge,ite_eq_right h.not_ge]
    rw [←mul_assoc, ← L.law _ hst _ (e _ ⟨h.le,ht⟩)]
    simp [mul_assoc]

lemma path_lift (p : I → H) (hp : Continuous p) :
    ∃ v : I → E, v 0 = 1 ∧ ∀ t, L.Follows p v t := by
  have hr : ∀ t : I, L.reached p t := by
    apply propagate (P:=L.reached p) 0 (L.reached_zero p)
    intro t
    let F := fun u : I × I => p u.1 * (p u.2)⁻¹
    have hf : Continuous F := (hp.comp continuous_fst).mul (hp.comp continuous_snd).inv
    have hn : F ⁻¹' L.U ∈ 𝓝 (t,t) :=
      hf.continuousAt.preimage_mem_nhds (by simpa [F] using L.nb)
    obtain ⟨s,hs,r,hr,hsub⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨u,v,ht,hI,hinc⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hs hr)
    filter_upwards [hI] with y hy
    constructor
    · apply L.advance p hp t y
      intro x hx
      exact hsub (show (x,t) ∈ s ×ˢ r from
        ⟨(hinc ⟨ht.1.trans hx.1,hx.2.trans hy.2⟩).1,(hinc ht).2⟩)
    · apply L.advance p hp y t
      intro x hx
      exact hsub (show (x,y) ∈ s ×ˢ r from
        ⟨(hinc ⟨hy.1.trans hx.1,hx.2.trans ht.2⟩).1,(hinc hy).2⟩)
  obtain ⟨v,hv,h⟩ := hr 1
  exact ⟨v,hv,fun t => h t t.2.2⟩

end Small
end HaefligerThurston.Paths
