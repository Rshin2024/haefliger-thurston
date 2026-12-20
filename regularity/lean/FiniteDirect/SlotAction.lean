import FiniteDirect.PathCover
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The geometric part of two-shift packing as an action on a set

The charts are actual translates of a single region. The value of the
packed map is specified pointwise. In the smooth application the extra
work is existence and rapidity of that map. We prove uniqueness,
multiplicativity, the two shift equations, and the initial-slot formula.
-/

noncomputable section
namespace FiniteOrderTools.Slots
open FiniteOrderTools.Summation

variable {G X : Type} [Group G] [MulAction G X]

abbrev Index := ℕ × ℕ
def read (x : Grid G) (ν : ℕ) (i : Index) := x (ν,i.1) i.2

structure Layout (G X : Type) [Group G] [MulAction G X] where
  region : Set X
  J : G
  R : G
  T : G
  commute : Commute R T

namespace Layout
variable (B : Layout G X)

def H (i : Index) := B.R ^ i.1 * B.T ^ i.2 * B.J

def Inside (p : X) := ∃ i q, q ∈ B.region ∧ p = B.H i • q

def Supported (x : Grid G) := ∀ ν i p, p ∉ B.region → read x ν i • p = p

/-- A pointwise packed value at one index. -/
structure Acts (x : Grid G) (ν : ℕ) (u : G) : Prop where
  chart : ∀ i p, p ∈ B.region → u • B.H i • p = B.H i • read x ν i • p
  outside : ∀ p, ¬B.Inside p → u • p = p

variable {B} {x y : Grid G} {ν : ℕ} {u v : G}

lemma Supported.preserves (h : B.Supported x) (ν i) (p : X) (hp : p ∈ B.region) :
    read x ν i • p ∈ B.region := by
  by_contra hn
  have he := h ν i _ hn
  have eq : read x ν i • p = p := MulAction.injective (read x ν i) he
  exact hn (eq.symm ▸ hp)

lemma Acts.mul (a : B.Acts x ν u) (b : B.Acts y ν v) (s : B.Supported y) :
    B.Acts (x*y) ν (u*v) := by
  constructor
  · intro i p hp
    rw [mul_smul,b.chart _ _ hp,a.chart _ _ (s.preserves ν i p hp)]
    change _ = B.H i • (read x ν i * read y ν i) • p
    rw [mul_smul (read x ν i)]
  · intro p hp
    rw [mul_smul,b.outside _ hp,a.outside _ hp]

variable [FaithfulSMul G X]

lemma Acts.unique (a : B.Acts x ν u) (b : B.Acts y ν v)
    (e : ∀ i, read x ν i = read y ν i) : u = v := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=X)
  intro p
  by_cases hp : B.Inside p
  · obtain ⟨i,q,hq,rfl⟩ := hp
    rw [a.chart _ _ hq,b.chart _ _ hq,e]
  · rw [a.outside _ hp,b.outside _ hp]

lemma Acts.move (a : B.Acts x ν u) (b : B.Acts y ν v)
    (g : G) (shift : Index → Index)
    (step : ∀ i, B.H (shift i) = g * B.H i)
    (next : ∀ i, read y ν (shift i) = read x ν i)
    (blank : ∀ i, i ∉ Set.range shift → read y ν i = 1) :
    g * u * g⁻¹ = v := by
  suffices h : g*u = v*g by rw [h,mul_inv_cancel_right]
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=X)
  intro p
  rw [mul_smul,mul_smul]
  by_cases hp : B.Inside p
  · obtain ⟨i,q,hq,rfl⟩ := hp
    rw [a.chart _ _ hq, ←mul_smul g (B.H i),←step,←mul_smul g (B.H i),←step,b.chart _ _ hq,next]
  rw [a.outside _ hp]
  by_cases hg : B.Inside (g • p)
  · obtain ⟨i,q,hq,eq⟩ := hg
    have hi : i ∉ Set.range shift := by
      rintro ⟨j,rfl⟩
      rw [step,mul_smul] at eq
      exact hp ⟨j,q,hq,MulAction.injective g eq⟩
    rw [eq,b.chart _ _ hq,blank _ hi,one_smul]
  · rw [b.outside _ hg]

lemma Acts.up (a : B.Acts x ν u) (b : B.Acts (rowUp x) ν v) :
    B.R * u * B.R⁻¹ = v := by
  apply a.move b _ (fun i => (i.1+1,i.2))
  · intro i; simp only [H,pow_succ',mul_assoc]
  · intro i; rfl
  · rintro ⟨r,j⟩ h
    cases r with
    | zero => rfl
    | succ r => exact False.elim (h ⟨(r,j),rfl⟩)

lemma Acts.col (a : B.Acts x ν u) (b : B.Acts (colUp x) ν v) :
    B.T * u * B.T⁻¹ = v := by
  apply a.move b _ (fun i => (i.1,i.2+1))
  · intro i
    simp only [H,pow_succ']
    rw [← mul_assoc B.T, ← mul_assoc B.T, (B.commute.pow_left i.1).symm.eq]
    simp only [mul_assoc]
  · intro i; rfl
  · rintro ⟨r,j⟩ h
    cases j with
    | zero => rfl
    | succ j => exact False.elim (h ⟨(r,j),rfl⟩)

lemma Acts.first (a : B.Acts x ν u) (h : B.Supported x)
    (empty : ∀ i, i ≠ (0,0) → read x ν i = 1) :
    B.J * read x ν (0,0) * B.J⁻¹ = u := by
  suffices z : B.J * read x ν (0,0) = u * B.J by rw [z,mul_inv_cancel_right]
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=X)
  intro p
  rw [mul_smul,mul_smul]
  have h0 : B.H (0,0) = B.J := by simp [H]
  by_cases hp : p ∈ B.region
  · simpa only [h0] using (a.chart (0,0) p hp).symm
  rw [h _ _ _ hp]
  by_cases he : B.Inside (B.J • p)
  · obtain ⟨i,q,hq,e⟩ := he
    have hi : i ≠ (0,0) := by
      rintro rfl; rw [h0] at e
      exact hp ((MulAction.injective B.J e).symm ▸ hq)
    rw [e, a.chart _ _ hq,empty i hi,one_smul]
  · rw [a.outside _ he]

end Layout
end FiniteOrderTools.Slots
