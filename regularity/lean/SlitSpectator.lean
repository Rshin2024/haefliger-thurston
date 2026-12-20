import SlitSmoothSheet
import TailSpectator

/-!
# Simultaneous integer spectator equations on smooth tails

The operator lifts the discrete solution and subtracts the same
chain homotopy for all the input columns. Naturality is required
only on the kernel of each selected-sheet test separately.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Real AffinePlot Placement.Linear Tail Tail.Bar

variable {I E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {a : Weight I} {X : Medium a E} {n p : ℕ}

namespace Medium

variable (X) (T : Bar X.val →+ Bar X.val)

def fill (m : ℕ) : X.model.A →+ X.model.A :=
  ((X.drawing.lift (m+1)).comp T).comp X.observations.vertices - X.homotopy

lemma fill_spec {F : J → TestMap X} {z : X.model.A}
    (hz : z ∈ (TestMap.relative F).C.cycles (n+1))
    (hg : T (X.observations.vertices z) ∈ (TestMap.targetComplex F).chain (n+2))
    (he : Bar.diff _ (T (X.observations.vertices z)) = X.observations.vertices z) :
    X.fill T (n+1) z ∈ (TestMap.relative F).fit (n+2) ∧
      X.model.d (X.fill T (n+1) z) = z := by
  have e := X.homotopy_boundary hz.1.1
  rw [show X.model.d z = 0 from hz.2,map_zero,add_zero] at e
  rw [fill,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  exact ⟨AddSubgroup.sub_mem _ (TestMap.lift_grade F hg) (TestMap.homotopy_grade F hz.1),
    by rw [map_sub,Medium.lift_boundary,he,e,sub_sub_cancel]⟩

lemma fill_respects {H : Type} [Group H] (φ : X.val →* H) (h : X.Respects φ)
    (g : Bar H →+ Bar H) (nat : ∀ z, Bar.push φ (T z) = g (Bar.push φ z))
    {z : X.model.A} (he : (X.observations.project φ).linear z = 0) (n : ℕ) :
    (X.observations.project φ).linear (X.fill T n z) = 0 := by
  have hh : Bar.push φ (T (X.observations.vertices z)) = 0 := by
    rw [nat,← Observations.vertex_project,he,map_zero,map_zero]
  rw [fill,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    map_sub,lift_respects h hh,homotopy_respects h he,sub_zero]

end Medium

def sheetMap (X : Medium a E) (S : I → Set E) :=
  X.observations.project (QuotientGroup.mk' ((exterior a S).mark.subgroupOf X.val))

def Solves (X : Medium a E) (D : Assembly.Domain X.model.complex)
    (S : K → I → Set E) (n : ℕ) (T : X.model.A →+ X.model.A) : Prop :=
  (∀ z ∈ D.C.cycles n, T z ∈ D.fit (n+1) ∧ X.model.d (T z) = z) ∧
    ∀ k z, (sheetMap X (S k)).linear z = 0 → (sheetMap X (S k)).linear (T z) = 0

theorem solves (U : Shape I E) (X : Medium a E) (e : U.mark a ≤ X.val)
    {S : K → I → Set E} (hs : Selected (U.solid a) S) (hp : 0 < p)
    (h : Vanishes (U.mark a) p) (hn : n < p) :
    ∃ T : X.model.A →+ X.model.A, Solves X (U.kernel X) S n T := by
  cases n with
  | zero =>
    refine ⟨0,?_,fun _ _ _ => map_zero _⟩
    intro z hz
    have he : z ∈ X.model.grade 0 := hz.1.1
    rw [Model.grade_zero,AddSubgroup.mem_bot] at he
    rw [he,map_zero,map_zero]
    exact ⟨AddSubgroup.zero_mem _,rfl⟩
  | succ n =>
    let A := (U.mark a).subgroupOf X.val
    let B := fun k => (exterior a (S k)).mark.subgroupOf X.val
    obtain ⟨T,g,hT,hg⟩ := Discrete.natural_filling A B
      (restrict_disjoint X.val hs.disjoint) hp
      ((Bar.vanishes_iff _ _).mp (subgroup_vanishing e h)) hn
    refine ⟨X.fill T (n+1),?_,?_⟩
    · intro z hz
      let F := TestMap.compact X (region_compatible (U.solid a))
      have hy := (TestMap.read F).onCycles (n+1) hz
      have hm : X.observations.vertices z ∈ TestMap.tests F := hy.1.2
      have eq : TestMap.tests F = Discrete.compact A := TestMap.compact_eq _ _
      rw [eq] at hm
      obtain ⟨h₁,h₂,h₃⟩ := hT _ hy.1.1 hm hy.2
      exact X.fill_spec T (F:=F) hz ⟨h₁,eq.symm ▸ h₂⟩ h₃
    exact fun k _ he => X.fill_respects T (QuotientGroup.mk' (B k))
      (X.respects_quotient _ (region_compatible (exterior a (S k)))) (g k) (hg k) he (n+1)

theorem Solves.spectator {U : Assembly.Domain X.model.complex}
    {S : K → I → Set E} {T : X.model.A →+ X.model.A} (h : Solves X U S n T)
    (z : J → X.model.A) (hz : ∀ j, z j ∈ U.C.cycles n) :
    (∀ j, T (z j) ∈ U.fit (n+1) ∧ X.model.d (T (z j)) = z j) ∧
    (∀ j, z j = 0 → T (z j) = 0) ∧
    ∀ k c l, (sheetMap X (S k)).linear (Discrete.row c z l) = 0 →
      (sheetMap X (S k)).linear (Discrete.row c (fun j => T (z j)) l) = 0 := by
  refine ⟨fun j => h.1 _ (hz j),fun _ he => by rw [he,map_zero],?_⟩
  intro k c l he
  rw [← Discrete.map_row]
  exact h.2 _ _ he

end HaefligerThurston.ThinArray.Slit
