import FullSlotBinary

/-!
# Finite splitting on compact simultaneous chains

Each coordinate projection extends by the constant plot on all other
coordinates. Under the ordinary lower hypothesis, subtracting these
extensions and the complementary projection gives an actual boundary
inside the same compact support system.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {I E B J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m p : ℕ} (D : Full I E B J A) (T S : Test A) (i : I)

def keepCompact (s : Finset I) :
    ChainMap (D.restrict T).source.C (D.restrict S).source.C where
  f := (D.keep s).linear
  grade _ _ h := (D.restrict T).map_source _ _ (fun _ => D.keep_active s T S) h
  commute _ _ _ := Map.commute _ _

def clearCompact (s : Finset I) :
    ChainMap (D.restrict T).source.C (D.restrict T).source.C where
  f := (D.clear s).linear
  grade _ _ h := (D.restrict T).map_source _ _ (fun _ => D.clear_active s T) h
  commute _ _ _ := Map.commute _ _

lemma keep_single_clear {i j : I} (e : i ≠ j) (z : D.model.A) :
    (D.keep {i}).linear ((D.clear {j}).linear z) = (D.keep {i}).linear z := by
  apply on_gen (f:=(D.keep {i}).linear.comp (D.clear {j}).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  apply congrArg (gen (M:=D.model))
  apply Entry.ext
  intro a
  change (D.keepEntry {i} (D.masked {j} x)).slot a = (D.keepEntry {i} x).slot a
  by_cases ha : a ∈ ({i} : Finset I)
  · rw [D.keep_in _ _ ha,D.keep_in _ _ ha]
    exact D.mask_out _ _ (mt Finset.mem_singleton.mp ((Finset.mem_singleton.mp ha).trans_ne e))
  rw [D.keep_out _ _ ha,D.keep_out _ _ ha]

lemma left_linear (z : (D.compactModel T).A) :
    (D.restrict T).active.inclusion.linear ((D.binary T i).left.linear z) =
    (D.keep {i}).linear ((D.restrict T).active.inclusion.linear z) := by
  apply on_gen (f:=(D.restrict T).active.inclusion.linear.comp (D.binary T i).left.linear)
    (g:=(D.keep {i}).linear.comp (D.restrict T).active.inclusion.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen]
  exact congrArg (gen (M:=D.model)) (D.left_value T i x)

lemma right_linear (z : (D.compactModel T).A) :
    (D.restrict T).active.inclusion.linear ((D.binary T i).right.linear z) =
    (D.clear {i}).linear ((D.restrict T).active.inclusion.linear z) := by
  apply on_gen (f:=(D.restrict T).active.inclusion.linear.comp (D.binary T i).right.linear)
    (g:=(D.clear {i}).linear.comp (D.restrict T).active.inclusion.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen]
  exact congrArg (gen (M:=D.model)) (D.right_value T i x)

variable [FiniteDimensional ℝ E] [Finite B]

theorem singleton (low : Basis.AcyclicBelow (ordinary E).complex n)
    {z : D.model.A} (hz : z ∈ (D.restrict T).source.C.cycles n) :
    z - (D.keep {i}).linear z - (D.clear {i}).linear z ∈ (D.restrict T).source.C.bounds n := by
  cases n with
  | zero =>
    have e : z ∈ D.model.grade 0 := hz.1.1
    rw [grade_zero,AddSubgroup.mem_bot] at e
    rw [e,map_zero,map_zero,sub_zero,sub_zero]
    exact AddSubgroup.zero_mem _
  | succ n =>
    obtain ⟨v,hv,rfl⟩ := (D.restrict T).source_image.mp hz.1
    have hd : (D.compactModel T).d v = 0 := by
      apply (D.restrict T).active_inj
      rw [← Map.commute,map_zero]
      exact hz.2
    let F := D.binary T i
    have e := F.formula ((D.room i).low low) hv
    rw [hd,map_zero,add_zero] at e
    refine ⟨_,(D.restrict T).source_image.mpr
      ⟨_,F.fill_grade ((D.compactModel T).grade_le _ hv),rfl⟩,?_⟩
    change D.model.d ((D.restrict T).active.inclusion.linear (F.fill v)) = _
    rw [Map.commute,e,map_sub,map_sub,D.left_linear,D.right_linear]

theorem finite_partition (low : Basis.AcyclicBelow (ordinary E).complex n)
    {z : D.model.A} (hz : z ∈ (D.restrict T).source.C.cycles n) (s : Finset I) :
    z - (D.clear s).linear z - ∑ i ∈ s, (D.keep {i}).linear z ∈
      (D.restrict T).source.C.bounds n := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [D.clear_empty,sub_self,Finset.sum_empty,sub_zero]
    exact AddSubgroup.zero_mem _
  | @insert i s hi ih =>
    have k : (D.clear {i}).linear z ∈ (D.restrict T).source.C.cycles n :=
      (D.clearCompact T {i}).onCycles _ hz
    have g := ih k
    rw [D.clear_union,Finset.union_comm,Finset.singleton_union,
      Finset.sum_congr (s₂:=s) rfl (fun j hj =>
        D.keep_single_clear (i:=j) (j:=i) (by rintro rfl;exact hi hj) z)] at g
    have e := (D.singleton T i low hz)
    rw [Finset.sum_insert hi]
    convert AddSubgroup.add_mem _ e g using 1
    abel

end HaefligerThurston.FiniteSlot.Full
