import ThinInternalBar
import ThinArrayRestricted
import ThinArrayTail

/-!
# A stronger weight chosen after lifting the finite cycle

The target subgroup of the transport has one fixed common rate. The
source of the transport retains a free witness over a stronger weight.
No claim about preserving the initial decay of arbitrary fillings enters.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Tail Tail.Bar Rapid Filter Assembly.Rates

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {w : Witness a} {p : ℕ}

def stage (w : Witness a) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] : Subgroup (I → Diff (D × P)) where
  carrier := {x | Over w x}
  one_mem' := Over.one _
  mul_mem' := Over.mul
  inv_mem' := Over.inv

def fixed (w : Witness a) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] := (stage w D P).map germ

def embed (w : Witness a) : fixed w D P →* tails a D P :=
  Subgroup.inclusion (Subgroup.map_mono (fun _ h => ⟨w,h⟩))

def atRate {x : I → Diff (D × P)} (hx : Over w x) : fixed w D P :=
  ⟨germ x,Subgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩

lemma fixed_out (z : fixed w D P) : ∃ x, ∃ h : Over w x, atRate h = z := by
  obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp z.property
  exact ⟨x,hx,Subtype.ext he⟩

structure Gap (a b : Weight I) where
  collar : Witness a
  fast : Dominates b.val collar.val
  le : collar.val ≤ b.val

lemma insert_gap (w : Witness a) : ∃ b : Weight I, Nonempty (Gap a b) ∧ Dominates w.val b.val := by
  let u := mid a.val w.val
  have hu := midway w.faster (fun i => (a.positive i).le) w.nonneg
  let v : Witness a := ⟨u,fun i => (a.positive i).le.trans (mid_ge _ _ _),hu.1⟩
  let b : Weight I := ⟨mid u w.val,fun i => lt_of_lt_of_le (a.positive i)
    ((mid_ge a.val w.val i).trans (mid_ge _ _ _)),v.proper.larger (mid_ge _ _)⟩
  have hv := midway hu.2 v.nonneg w.nonneg
  exact ⟨b,⟨v,hv.1,mid_ge _ _⟩,hv.2⟩

lemma retag {u : Witness b} {x : I → Diff (D × P)} (h : Over w x)
    (e : u.val = w.val) : Over u x := by
  constructor
  · rw [e]
    exact h.decay
  · rw [e]
    exact h.supports

lemma Gap.le_arrays (V : Gap a b) : arrays b D P ≤ arrays a D P := by
  rintro x ⟨u,h⟩
  exact ⟨⟨u.val,u.nonneg,u.faster.trans (V.fast.trans V.collar.faster)⟩,retag h rfl⟩

def Gap.drop (V : Gap a b) : tails b D P →* tails a D P :=
  Subgroup.inclusion (Subgroup.map_mono V.le_arrays)

lemma Gap.drop_injective (V : Gap a b) :
    Function.Injective (V.drop (D:=D) (P:=P)) := Subgroup.inclusion_injective _

lemma labels_stronger (s : List (tails a D P)) :
    ∃ (b : Weight I) (V : Gap a b), ∀ x ∈ s, ∃ y, V.drop y = x := by
  classical
  choose φ hφ using project_surjective a D P
  obtain ⟨w,hw⟩ := arrays_common a (s.map φ).toFinset
  obtain ⟨b,⟨V⟩,hb⟩ := insert_gap w
  refine ⟨b,V,?_⟩
  intro x hx
  have ho := hw _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  have he : (φ x).val ∈ arrays b D P := ⟨⟨w.val,w.nonneg,hb⟩,retag ho rfl⟩
  exact ⟨project b ⟨_,he⟩,hφ x⟩

theorem stronger (hp : 0 < p) (z : ReducedH (tails a D P) p) :
    ∃ (b : Weight I) (V : Gap a b) (x : ReducedH (tails b D P) p),
      rmap V.drop p x = z := by
  obtain ⟨v,rfl⟩ := cls_surj _ _ z
  obtain ⟨s,hs⟩ := labels (H:=tails a D P) v.val
  obtain ⟨b,V,hV⟩ := labels_stronger s
  let f := V.drop (D:=D) (P:=P)
  let r := Function.invFun f
  have hinj : Function.Injective f := V.drop_injective
  have hr : r 1 = 1 := (congrArg r (map_one f).symm).trans (Function.leftInverse_invFun hinj _)
  have e : push f (relabel r v.val) = v.val := by
    rw [push,relabel_comp _ hr]
    nth_rw 2 [← relabel_id v.val]
    apply hs
    intro y hy
    obtain ⟨x,rfl⟩ := hV _ hy
    exact congrArg f (Function.leftInverse_invFun hinj x)
  have h := relabel_grade r v.property.1.1
  have hd : diff _ (relabel r v.val) = 0 := by
    apply bar_injective hinj
    rw [push_diff,e,map_zero]
    exact v.property.2
  exact ⟨b,V,cls _ _ ⟨_,⟨h,grade_reduced hp h⟩,hd⟩,
    congrArg (cls _ _) (Subtype.ext e)⟩

end HaefligerThurston.ThinArray.Internal
