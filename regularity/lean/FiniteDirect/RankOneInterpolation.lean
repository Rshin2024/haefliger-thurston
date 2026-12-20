import FiniteDirect.Order
import FiniteDirect.RankOneSign

/-! Deformation of framed vertices onto the two reference vertices. -/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.RankOne
open LineArc
open scoped Topology unitInterval

def blend (M : G) (t : I) : EndL :=
  (1-t.val) • (normal (negative M)).val + t.val • M.val

lemma blend_factor (M : G) (t : I) :
    factor (blend M t) =
      (1-t.val)*factor (normal (negative M)).val + t.val*factor M.val := by
  simp only [factor,blend,add_apply,smul_apply,
    map_add,map_smul,smul_eq_mul]

private lemma mix_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : I) :
    0 < (1-t.val)*x + t.val*y := by
  by_cases e : t.val = 0
  · simpa only [e,sub_zero,one_mul,zero_mul,add_zero] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (unitInterval.one_minus_nonneg t) hx.le)
    (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm e)) hy)

lemma blend_unit (M : G) (t : I) : IsUnit (blend M t) := by
  apply factor_unit
  rw [blend_factor]
  rcases lt_or_gt_of_ne (slope_ne M) with h | h
  · have e : negative M = true := by simp [negative,h]
    rw [e,slope_neg]
    have k := mix_pos one_pos (neg_pos.mpr h) t
    linarith
  have e : negative M = false := by simp [negative,h.not_gt]
  rw [e,slope_one]
  exact (mix_pos one_pos h t).ne'

def mixFrame (M : G) (t : I) : G := (blend_unit M t).unit

lemma mixFrame_val (M : G) (t : I) : (mixFrame M t).val = blend M t :=
  (blend_unit M t).unit_spec

@[simp] lemma mix_zero (M : G) : mixFrame M 0 = normal (negative M) := by
  apply Units.ext
  rw [mixFrame_val]
  simp [blend]

@[simp] lemma mix_one (M : G) : mixFrame M 1 = M := by
  apply Units.ext
  rw [mixFrame_val]
  simp [blend]

@[simp] lemma mix_normal (b : Bool) (t : I) : mixFrame (normal b) t = normal b := by
  apply Units.ext
  rw [mixFrame_val,blend,negative_normal,←add_smul,sub_add_cancel,one_smul]

lemma mix_cont : Continuous (fun z : G × I => mixFrame z.1 z.2) := by
  apply (Units.isOpenEmbedding_val (R:=EndL)).isEmbedding.continuous_iff.mpr
  have e : Continuous (fun z : G × I => blend z.1 z.2) :=
    ((continuous_const.sub continuous_snd.subtype_val).smul
      (Units.continuous_val.comp ((locally_constant normal).comp continuous_fst))).add
      (continuous_snd.subtype_val.smul (Units.continuous_val.comp continuous_fst))
  exact e.congr fun z => (mixFrame_val z.1 z.2).symm

def reference (b : Bool) : Label 1 := (0,normal b)

def joinLabel (v : Label 1) : Path (reference (negative v.2)) v where
  toFun t := (t.val • v.1,mixFrame v.2 t)
  continuous_toFun := (continuous_subtype_val.smul continuous_const).prodMk
    (mix_cont.comp (continuous_const.prodMk continuous_id))
  source' := by simp [reference]
  target' := by simp

lemma joinLabel_cont : Continuous (fun p : Label 1 × I => joinLabel p.1 p.2) := by
  change Continuous (fun p : Label 1 × I => (p.2.val • p.1.1,mixFrame p.1.2 p.2))
  have a : Continuous (fun p : Label 1 × I => p.2.val • p.1.1) := by fun_prop
  have b : Continuous (fun p : Label 1 × I => (p.1.2,p.2)) := by fun_prop
  have c := mix_cont.comp b
  simp only [Function.comp_def] at c
  exact a.prodMk c

lemma joinLabel_reference (b : Bool) (t : I) :
    joinLabel (reference b) t = reference b := by
  change (t.val • (0:L),mixFrame (normal b) t) = _
  rw [smul_zero,mix_normal]
  rfl

end FiniteOrderTools.FiniteGerms.RankOne
