import FourierSchedule
import AffinePlotDescend
/-!
# The actual torus group, lifts and the small-displacement chart

The same construction works for the lift group and for its image as
permutations of the torus. On the image a small lift is unique. Off
the displacement chart the section is the formal identity.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G]

omit [DecidableEq ι] in
lemma orientation {f j : Torus.Field ι} (hf : ContDiff ℝ ∞ f) (hj : ContDiff ℝ ∞ j)
    (e : j ∘ f = id) : Positive (f ∘ f) := by
  let d := fun x => (fderiv ℝ f x).det
  have hc : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
  have hn (x) : d x ≠ 0 := by
    have h := det_product hj hf x
    rw [e,det_id] at h
    exact (mul_ne_zero_iff.mp (h ▸ one_ne_zero : (fderiv ℝ j (f x)).det * d x ≠ 0)).2
  have sign (x y) (hx : 0 < d x) : 0 < d y := by
    by_contra! hy
    obtain ⟨z,hz⟩ := intermediate_value_univ y x hc
      (show (0:ℝ) ∈ Set.Icc (d y) (d x) from ⟨hy,hx.le⟩)
    exact hn z hz
  intro x
  rw [det_product hf hf]
  change 0 < d (f x) * d x
  rcases (hn x).lt_or_gt with hx|hx
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne
      (not_lt.mp (fun h => hx.not_gt (sign _ x h))) (hn _)) hx
  · exact mul_pos (sign _ _ hx) hx

omit [DecidableEq ι] in
lemma positive_flow {U : Torus.Field ι} (hu : Regular U) : Positive (omega U) := by
  have h : wind U (-(1/2)) ∘ wind U (1/2) = id := by
    funext x;rw [Function.comp_apply,hu.law,neg_add_cancel,hu.initial,id_eq]
  have e : omega U = wind U (1/2) ∘ wind U (1/2) := by
    funext x;rw [Function.comp_apply,hu.law,show (1:ℝ)/2+1/2=1 by norm_num];rfl
  rw [e]
  exact orientation (hu.atTime _) (hu.atTime _) h

def flow (t : ℝ) (x : F ι H n) : Lifts ι := by
  have h := Stage.regular t x
  exact ⟨(h.homeo 1).toEquiv,h.atTime 1,h.atTime (-1),
    fun v => h.shift _ (h.per v) 1,positive_flow h⟩

omit [DecidableEq ι] in
lemma action_flow (t : ℝ) (x : F ι H n) : action (flow t x) = omega (Stage.field t x) := rfl

omit [DecidableEq ι] in
lemma action_injective (ι : Type) [Fintype ι] : Function.Injective (action (ι:=ι)) :=
  fun _ _ h => Subtype.ext (Equiv.ext (congrFun h))

lemma flow_one (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) (t : ℝ) :
    flow t (1 : F ι H n) = 1 := by
  apply action_injective ι
  rw [action_flow,Stage.field,Stage.one_jet,action_one]
  simp only [total,Pi.zero_apply,smul_zero,Finset.sum_const_zero,omega_zero]

omit [DecidableEq ι] in
lemma commutes_flow {S : Set (Space ι)} {x : F ι H n} (h : supported S x) (t : ℝ) :
    commutes S (action (flow t x)) :=
  fun v hv => (Stage.regular t x).shift v (Stage.field_fixed (h v hv) t) 1

structure Projection (ι : Type) [Fintype ι] (G : Type) [Monoid G] where
  ρ : Lifts ι →* G
  deck : ∀ f g, ρ f = ρ g → ∃ v : Deck ι, ∀ x, action f x = v.val + action g x

def lifts (ι : Type) [Fintype ι] : Projection ι (Lifts ι) where
  ρ := MonoidHom.id _
  deck f g h := ⟨0,by change f=g at h;subst g;intro x;exact (zero_add _).symm⟩

abbrev Actual (ι : Type) [Fintype ι] := ↥(descend (ι:=ι)).range

def torus (ι : Type) [Fintype ι] : Projection ι (Actual ι) where
  ρ := (descend (ι:=ι)).rangeRestrict
  deck f g h := (deck_ambiguity f g).mp (congrArg Subtype.val h)

def SmallLift (f : Lifts ι) := Near (1/4) (action f) id

omit [DecidableEq ι] in
lemma small_one (ι : Type) [Fintype ι] : SmallLift (1:Lifts ι) := by
  intro x;rw [action_one,sub_self,norm_zero];norm_num

namespace Projection
variable (π : Projection ι G)

omit [DecidableEq ι] in
lemma same_sym {f g : Lifts ι} (e : π.ρ f = π.ρ g)
    {S : Set (Space ι)} (h : commutes S (action g)) : commutes S (action f) := by
  obtain ⟨a,ha⟩ := π.deck f g e
  intro v hv x
  rw [ha,ha,h v hv,add_left_comm]

omit [DecidableEq ι] in
lemma small_injective {f g : Lifts ι} (e : π.ρ f = π.ρ g) (hf : SmallLift f) (hg : SmallLift g) :
    f = g := by
  obtain ⟨v,hv⟩ := π.deck f g e
  have hh := (Near.trans hf (Near.symm hg)) 0
  rw [hv,add_sub_cancel_right] at hh
  have he := short_lattice v (by linarith)
  apply action_injective ι
  funext x;rw [hv,he];exact zero_add _

def HasSmall (g : G) := ∃ f, SmallLift f ∧ π.ρ f = g

def evaluate (t : ℝ) (x : F ι H n) := π.ρ (flow t x)

open Classical in
def sectionAt (H : Radius) (n : ℕ) (t : ℝ) (g : G) : F ι H n :=
  if h : π.HasSmall g then Stage.sectionOf H n t (action h.choose) else 1

lemma section_small (H : Radius) (n : ℕ) (t : ℝ) {f : Lifts ι} {g : G}
    (hf : SmallLift f) (e : π.ρ f=g) :
    π.sectionAt H n t g = Stage.sectionOf H n t (action f) := by
  have h : π.HasSmall g := ⟨f,hf,e⟩
  have he := π.small_injective (h.choose_spec.2.trans e.symm) h.choose_spec.1 hf
  rw [sectionAt,dite_eq_left h,he]

lemma section_one (H : Radius) (n : ℕ) (t : ℝ) : π.sectionAt H n t 1 = 1 := by
  rw [π.section_small H n t (small_one ι) (map_one π.ρ),action_one,Stage.section_id]

lemma section_support (H : Radius) (n : ℕ) {t : ℝ} (ht : 0<t) (hu : t≤1)
    {S : Set (Space ι)} {f : Lifts ι} {g : G} (e : π.ρ f=g) (h : commutes S (action f)) :
    supported S (π.sectionAt H n t g) := by
  unfold sectionAt
  split
  next u =>
    have hs := π.same_sym (u.choose_spec.2.trans e.symm) h
    exact fun v hv a _ => Taylor.canonical_shift n ht hu H.property
      (AffinePlot.Sheets.chart u.choose) (hs v hv) a
  · exact fun _ _ _ _ _ => rfl

end Projection
end HaefligerThurston.Fourier
