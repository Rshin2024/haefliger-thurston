import DerivativeTails

/-!
# Keep the second path and a shrinking tail of the first

A point of the side of the lifting prism already carries its own path.
As its time t advances, delete the initial t/2 of the joined path.
At t = 1 the remaining path is exactly the prescribed second segment.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells
variable {Y : Type} [TopologicalSpace Y] {x y v : Y}

def half (t : I) : I := ⟨t.val/2, by constructor <;> linarith [t.property.1,t.property.2]⟩

lemma half_cont : Continuous half :=
  (continuous_subtype_val.div_const 2).subtype_mk _

def joined (p : Path x y) (q : Path y v) : Ending v :=
  ⟨(p.trans q).toContinuousMap,(p.trans q).target⟩

def slide (p : Path x y) (q : Path y v) : C(I,Ending v) :=
  ⟨fun t => shorten v (half t,joined p q),
    (shorten v).continuous.comp (half_cont.prodMk continuous_const)⟩

lemma slide_start (p : Path x y) (q : Path y v) :
    slide p q 0 = joined p q := by
  have h : half 0 = 0 := Subtype.ext (zero_div _)
  exact (congrArg (fun t => shorten v (t,joined p q)) h).trans (short_zero _)

lemma slide_end (p : Path x y) (q : Path y v) :
    slide p q 1 = ⟨q.toContinuousMap,q.target⟩ := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  let t := Set.Icc.convexComb (half 1) 1 s
  have ht : 1/2 ≤ t.val := by
    change 1/2 ≤ (1 - s.val)*(1/2) + s.val*(1:ℝ)
    linarith [s.property.1]
  have eq : 2 * t.val - 1 = s.val := by
    change 2*((1-s.val)*(1/2) + s.val*(1:ℝ))-1 = s.val
    ring
  change p.trans q t = q s
  rw [← Path.extend_apply,Path.extend_trans_of_half_le _ _ ht,eq,Path.extend_apply]

lemma slide_begin (p : Path x y) (q : Path y v) (t : I) :
    (slide p q t).val 0 = p t := by
  have ht : (half t).val ≤ 1/2 := div_le_div_of_nonneg_right t.property.2 (by norm_num)
  have eq : 2 * (half t).val = t.val := by
    change 2*(t.val/2) = t.val
    ring
  refine (short_begin (joined p q) (half t)).trans ?_
  change p.trans q (half t) = p t
  rw [← Path.extend_apply,Path.extend_trans_of_le_half _ _ ht,eq,Path.extend_apply]

variable {Z : Type} [TopologicalSpace Z] {a b : Z → Y}

lemma joined_cont (p : ∀ z, Path (a z) (b z)) (q : ∀ z, Path (b z) v)
    (hp : Continuous (fun c : Z × I => p c.1 c.2))
    (hq : Continuous (fun c : Z × I => q c.1 c.2)) :
    Continuous (fun z => joined (p z) (q z)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Path.trans_continuous_family p hp q hq

lemma slide_cont (p : ∀ z, Path (a z) (b z)) (q : ∀ z, Path (b z) v)
    (hp : Continuous (fun c : Z × I => p c.1 c.2))
    (hq : Continuous (fun c : Z × I => q c.1 c.2)) :
    Continuous (fun z => slide (p z) (q z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (shorten v).continuous.comp ((half_cont.comp continuous_snd).prodMk
    ((joined_cont p q hp hq).comp continuous_fst))

end HaefligerThurston.DerivativeLift
