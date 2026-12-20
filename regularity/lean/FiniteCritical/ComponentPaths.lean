import FiniteCritical.ComponentFamily
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Compactly supported isotopies and their relative-endpoint path group

A path has one uniform compact support and continuous spatial derivatives
through order r. Path multiplication is pointwise. The compact support
of a homotopy is uniform on the whole parameter square.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric
open scoped unitInterval ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ)

/-- All compactly supported isotopies based at the identity. -/
def based : Subgroup (I → Perm E) where
  carrier := {p | p 0 = 1 ∧ Family r p}
  one_mem' := ⟨rfl,Family.one _⟩
  mul_mem' {p q} hp hq := ⟨by rw [Pi.mul_apply,hp.1,hq.1,one_mul], hp.2.mul hq.2⟩
  inv_mem' {p} hp := ⟨by rw [Pi.inv_apply,hp.1,inv_one],hp.2.inv⟩

abbrev Paths := ↥(based E r)

def evaluate (t : I) : Paths E r →* Perm E where
  toFun p := p.val t
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exactly the endpoints of compactly supported C^r isotopies. -/
def component : Subgroup (Perm E) := (evaluate E r 1).range

def endpoint : Paths E r →* component E r := (evaluate E r 1).rangeRestrict

theorem endpoint_surjective : Function.Surjective (endpoint E r) :=
  (evaluate E r 1).rangeRestrict_surjective

variable {E r}

@[simp] theorem evaluate_apply (t : I) (p : Paths E r) :
    evaluate E r t p = p.val t := rfl

@[simp] theorem start (p : Paths E r) : p.val 0 = 1 := p.property.1

theorem family (p : Paths E r) : Family r p.val := p.property.2

theorem mem_component_iff (g : Perm E) :
    g ∈ component E r ↔ ∃ p : I → Perm E, p 0 = 1 ∧ Family r p ∧ p 1 = g := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,start p,family p,rfl⟩
  · rintro ⟨p,h₀,h,h₁⟩
    exact ⟨⟨p,h₀,h⟩,h₁⟩

theorem component_support (g : component E r) :
    ∃ R : ℝ, Shift.Supported (closedBall (0:E) R) g.val := by
  obtain ⟨p,_,h,h₁⟩ := (mem_component_iff _).mp g.property
  obtain ⟨R,hR⟩ := h.support
  exact ⟨R,h₁ ▸ hR 1⟩

theorem component_regular (g : component E r) :
    ContDiff ℝ r (g.val : E → E) ∧ ContDiff ℝ r (g.val.symm : E → E) := by
  obtain ⟨p,_,h,h₁⟩ := (mem_component_iff _).mp g.property
  rw [← h₁]
  exact ⟨h.jets.regular 1,h.back 1⟩

/-- The first parameter is homotopy time. -/
def Relative (p q : Paths E r) : Prop :=
  ∃ H : I × I → Perm E, Family r H ∧
    (∀ t, H (0,t) = q.val t) ∧ (∀ t, H (1,t) = p.val t) ∧
    (∀ s, H (s,0) = 1) ∧ (∀ s, H (s,1) = q.val 1)

theorem Relative.refl (p : Paths E r) : Relative p p :=
  ⟨p.val ∘ Prod.snd,(family p).precomp continuous_snd,
    fun _ => rfl,fun _ => rfl,fun _ => start p,fun _ => rfl⟩

theorem Relative.mul {p q u v : Paths E r} (h : Relative p q) (k : Relative u v) :
    Relative (p*u) (q*v) := by
  obtain ⟨H,hH,a,b,c,d⟩ := h
  obtain ⟨K,hK,e,f,g,j⟩ := k
  refine ⟨fun x => H x * K x,hH.mul hK,?_,?_,?_,?_⟩
  · intro t; dsimp only; rw [a,e]; rfl
  · intro t; dsimp only; rw [b,f]; rfl
  · intro s; dsimp only; rw [c,g,one_mul]
  · intro s; dsimp only; rw [d,j]; rfl

theorem Relative.inv {p q : Paths E r} (h : Relative p q) : Relative p⁻¹ q⁻¹ := by
  obtain ⟨H,hH,a,b,c,d⟩ := h
  refine ⟨fun x => (H x)⁻¹,hH.inv,?_,?_,?_,?_⟩
  · intro t; dsimp only; rw [a]; rfl
  · intro t; dsimp only; rw [b]; rfl
  · intro s; dsimp only; rw [c,inv_one]
  · intro s; dsimp only; rw [d]; rfl

theorem Relative.end_eq {p q : Paths E r} (h : Relative p q) : p.val 1 = q.val 1 := by
  obtain ⟨H,_,_,b,_,d⟩ := h
  exact (b 1).symm.trans (d 1)

variable (E r)

/-- Paths contractible relative to the endpoints. -/
def null : Subgroup (Paths E r) where
  carrier := {p | Relative p 1}
  one_mem' := Relative.refl _
  mul_mem' {p q} hp hq := by
    change Relative p 1 at hp
    change Relative q 1 at hq
    change Relative (p*q) 1
    simpa only [mul_one] using hp.mul hq
  inv_mem' {p} hp := by
    change Relative p 1 at hp
    change Relative p⁻¹ 1
    simpa only [inv_one] using hp.inv

instance null_normal : (null E r).Normal where
  conj_mem p hp q := by
    change Relative p 1 at hp
    change Relative (q*p*q⁻¹) 1
    simpa only [mul_one,mul_inv_cancel] using ((Relative.refl q).mul hp).mul (Relative.refl q⁻¹)

/-- Based paths modulo compactly supported homotopies relative to both ends. -/
abbrev PathGroup := Paths E r ⧸ null E r

def project : Paths E r →* PathGroup E r := QuotientGroup.mk' (null E r)

theorem project_surjective : Function.Surjective (project E r) :=
  QuotientGroup.mk'_surjective _

variable {E r}

theorem project_eq_iff (p q : Paths E r) :
    project E r p = project E r q ↔ Relative p q := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  change QuotientGroup.mk (p*q⁻¹) = (1 : PathGroup E r) ↔ _
  rw [QuotientGroup.eq_one_iff]
  change Relative (p*q⁻¹) 1 ↔ Relative p q
  constructor
  · intro h
    simpa only [inv_mul_cancel_right,one_mul] using h.mul (Relative.refl q)
  · intro h
    simpa only [mul_inv_cancel] using h.mul (Relative.refl q⁻¹)

end Critical.Component
