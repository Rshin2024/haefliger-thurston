import FiniteDirect.GermPathLift

/-! Descending a homotopy through a collapsed boundary. -/
noncomputable section
namespace FiniteOrderTools.Extension
open scoped Topology unitInterval
open Hur
variable {k n : ℕ} {X : Type} [TopologicalSpace X] {x y : X}

variable {Y : Type} [TopologicalSpace Y]

def over (q : C(S k,Y)) : C(I × S k,I × Y) := (ContinuousMap.id I).prodMap q

lemma descend (q : C(S k,Y)) (sq : Function.Surjective q)
    (hq : Topology.IsQuotientMap (over q))
    (fib : ∀ {a b}, q a = q b → a = b ∨ (Rim a ∧ Rim b))
    (f : C(Y,X)) (H : (f.comp q).Homotopy (ContinuousMap.const _ x))
    (he : ∀ r t u, Rim t → Rim u → H (r,t) = H (r,u)) :
    f.Homotopic (ContinuousMap.const _ x) := by
  have e : Function.FactorsThrough H.toContinuousMap (over q) := by
    rintro ⟨r,t⟩ ⟨s,u⟩ h
    change (r,q t) = (s,q u) at h
    obtain ⟨rfl,j⟩ := Prod.mk.inj h
    rcases fib j with rfl|⟨a,b⟩
    · rfl
    exact he r t u a b
  let G := hq.lift H.toContinuousMap e
  have h (r : I) (t : S k) : G (r,q t) = H (r,t) :=
    ContinuousMap.congr_fun (hq.lift_comp _ e) (r,t)
  refine ⟨⟨G,?_,?_⟩⟩
  · intro a
    obtain ⟨t,rfl⟩ := sq a
    exact (h _ _).trans (H.apply_zero t)
  intro a
  obtain ⟨t,rfl⟩ := sq a
  exact (h _ _).trans (H.apply_one t)

lemma collapse_null (hk : 0 < k) (h₀ : Subsingleton (π_ 0 X x))
    (hₖ : Subsingleton (π_ k X x))
    (q : C(S k,Y)) (sq : Function.Surjective q)
    (hq : Topology.IsQuotientMap (over q))
    (fib : ∀ {a b}, q a = q b → a = b ∨ (Rim a ∧ Rim b))
    (flat : ∀ a b, Rim a → Rim b → q a = q b)
    (f : C(Y,X)) : f.Homotopic (ContinuousMap.const _ x) := by
  obtain ⟨u,hu⟩ := SphereGlue.rim_point hk
  have hb : Based (f (q u)) (f.comp q) := fun t ht => congrArg f (flat t u ht hu)
  obtain ⟨H,e⟩ := contract hk hb h₀ hₖ
  exact descend q sq hq fib f H e

end FiniteOrderTools.Extension
