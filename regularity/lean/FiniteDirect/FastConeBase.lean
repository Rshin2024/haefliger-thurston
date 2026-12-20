import FiniteDirect.Order
import FiniteDirect.FrameRealize
import FiniteDirect.GermStringsLink
import FiniteCritical.HurBoxMap

/-! A common framed source for a finite cover of transverse coordinates. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped Topology unitInterval Classical
open Hur Nerve Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

/-- One germ to each chart, identifying its frame and respecting transitions. -/
structure Cone (d : FramedCover n m X) (f : C(X,Model n)) (M : C(X,FiniteGerms.GL (Model n))) where
  h : IX m → X → Arrow (Model n)
  cont : ∀ i, ContinuousOn (h i) (d.U i)
  source : ∀ i x, x ∈ d.U i → src (h i x) = f x
  target : ∀ i x, x ∈ d.U i → tgt (h i x) = d.v i x
  frame : ∀ i x, x ∈ d.U i → derivative (h i x) * M x = d.M i x
  product : ∀ i j x, x ∈ d.U i → x ∈ d.U j →
    RepresentsProduct (h i x) (d.a i j x) (h j x)

/-- The one-vertex string with prescribed frame. -/
def single (p : Model n × FiniteGerms.GL (Model n)) : FramedString n 0 where
  str := atVertex p.1 0
  M _ := p.2
  frame _ _ := by
    change derivative (unit p.1) * p.2 = p.2
    rw [derivative_unit, one_mul]

def vertex (n : ℕ) : C(Model n × FiniteGerms.GL (Model n), Framed n) :=
  ⟨fun p => (single p).point (stdSimplex.vertex 0), by
    refine FramedString.continuous_point single _ ?_ (fun _ => continuous_snd) continuous_const
    apply Continuous.subtype_mk
    exact (continuous_pi fun _ => continuous_fst).prodMk
      (continuous_pi fun _ => continuous_pi fun _ => continuous_unit.comp continuous_fst)⟩

lemma first_only (s : FramedString n m) (t : S m) (h : ∀ j : IX m, j ≠ 0 → t.val j = 0) :
    s.point t = vertex n (s.str.val.1 0,s.M 0) := by
  induction m with
  | zero =>
    let _ : Subsingleton (Fin (0+1)) := ⟨fun i j => Fin.ext (by omega)⟩
    rw [Sticks.single t]
    apply FramedString.point_congr
    · intro i _
      rw [Subsingleton.elim i 0]
      rfl
    · intro i j _ _
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
      exact s.str.property.identity 0
    · intro i _
      rw [Subsingleton.elim i 0]
      rfl
  | succ m ih =>
    obtain ⟨u,rfl⟩ := insert_of_zero (Fin.last (m+1)) t (h _ (by simp))
    rw [FramedString.point_face]
    have h' (j : IX m) (hj : j ≠ 0) : u.val j = 0 := by
      rw [← insert_other (Fin.last (m+1)) u j]
      exact h _ (Fin.succAbove_ne_zero (by simp) hj)
    rw [ih _ _ h']
    change vertex n (s.str.val.1 ((Fin.last (m+1)).succAbove 0),
      s.M ((Fin.last (m+1)).succAbove 0)) = _
    rw [Fin.succAbove_last,Fin.castSucc_zero]

namespace Cone

variable {d : FramedCover n m X} {f : C(X,Model n)} {M : C(X,FiniteGerms.GL (Model n))}
    (s : Cone d f M)

def domain (d : FramedCover n m X) : IX (m+1) → Set X :=
  Fin.cons (α := fun _ => Set X) univ d.U

def object (d : FramedCover n m X) (f : C(X,Model n)) : IX (m+1) → X → Model n :=
  Fin.cons (α := fun _ => X → Model n) f d.v

def strand : IX (m+1) → X → Arrow (Model n) :=
  Fin.cons (α := fun _ => X → Arrow (Model n)) (unit ∘ f) s.h

lemma domain_open (d : FramedCover n m X) (j : IX (m+1)) : IsOpen (domain d j) := by
  cases j using Fin.cases with
  | zero => exact isOpen_univ
  | succ i => simpa only [domain,Fin.cons_succ] using d.isOpen i

lemma object_cont (d : FramedCover n m X) (f : C(X,Model n)) (j : IX (m+1)) :
    ContinuousOn (object d f j) (domain d j) := by
  cases j using Fin.cases with
  | zero => exact f.continuous.continuousOn
  | succ i => simp only [object,domain,Fin.cons_succ]; exact d.cv i

lemma strand_cont (j : IX (m+1)) : ContinuousOn (s.strand j) (domain d j) := by
  cases j using Fin.cases with
  | zero => exact (continuous_unit.comp f.continuous).continuousOn
  | succ i => simp only [strand,domain,Fin.cons_succ]; exact s.cont i

def link (j : IX (m+1)) (x : X) (hx : x ∈ domain d j) :
    Link (f x) (object d f j x) := by
  refine ⟨s.strand j x, ?_, ?_⟩
  · cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [strand,domain,Fin.cons_succ] at hx ⊢
      exact s.source i x hx
  · cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [strand,object,domain,Fin.cons_succ] at hx ⊢
      exact s.target i x hx

/-- Ratios of arrows from the same source give all transitions, in both directions. -/
def arrow (i j : IX (m+1)) (x : X) : Arrow (Model n) :=
  if h : x ∈ domain d i ∩ domain d j then
    ((s.link i x h.1).ratio (s.link j x h.2)).val else unit (f x)

lemma arrow_eq (i j : IX (m+1)) (x : X) (hi : x ∈ domain d i) (hj : x ∈ domain d j) :
    s.arrow i j x = ((s.link i x hi).ratio (s.link j x hj)).val := by
  rw [arrow,dite_eq_left (show x ∈ domain d i ∩ domain d j from ⟨hi,hj⟩)]

lemma arrow_cont (i j : IX (m+1)) :
    ContinuousOn (s.arrow i j) (domain d i ∩ domain d j) := by
  let U := domain d i ∩ domain d j
  let a := fun x : U => s.link i x.val x.property.1
  let b := fun x : U => s.link j x.val x.property.2
  have ha : Continuous fun x : U => (a x).val :=
    (s.strand_cont i).comp_continuous continuous_subtype_val fun x => x.property.1
  have hb : Continuous fun x : U => (b x).val :=
    (s.strand_cont j).comp_continuous continuous_subtype_val fun x => x.property.2
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (Link.ratio_cont (a := a) (b := b) ha hb).congr
    (fun x => (s.arrow_eq i j x.val x.property.1 x.property.2).symm)

lemma old_arrow (i j : IX m) (x : X) (hi : x ∈ d.U i) (hj : x ∈ d.U j) :
    s.arrow i.succ j.succ x = d.a i j x := by
  have ui : x ∈ domain d i.succ := by simpa only [domain,Fin.cons_succ] using hi
  have uj : x ∈ domain d j.succ := by simpa only [domain,Fin.cons_succ] using hj
  let b : Link (object d f i.succ x) (object d f j.succ x) :=
    ⟨d.a i j x, by rw [object,Fin.cons_succ]; exact d.source i j x hi hj,
      by rw [object,Fin.cons_succ]; exact d.target i j x hi hj⟩
  have he : (s.link i.succ x ui).follow b = s.link j.succ x uj := by
    apply Link.ext
    refine unique_product ((s.link i.succ x ui).witness b) ?_
    change RepresentsProduct (s.strand i.succ x) (d.a i j x) (s.strand j.succ x)
    rw [strand,Fin.cons_succ,Fin.cons_succ]
    exact s.product i j x hi hj
  rw [s.arrow_eq _ _ _ ui uj, ← he, Link.ratio_follow]

end Cone
end FiniteOrderTools.FiniteGerms.Fast
