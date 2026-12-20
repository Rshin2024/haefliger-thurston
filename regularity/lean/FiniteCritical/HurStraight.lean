import FiniteCritical.HurCover

/-! Coherently straighten all singular simplices of a given degree.
In the target degree every boundary is sent to the base point, and
the deformation preserves relative classes on based inputs. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

def Compress (y : Y) (k : ℕ) : Prop :=
  ∀ (f : C(S k,Y)), Based y f →
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = f t) ∧
      (∀ t, H (1,t) = y) ∧ ∀ r t, Rim t → H (r,t) = y

namespace Prism

def lastMap (d : D Y k) (f : C(S k,Y)) : C(S k,Y) :=
  ⟨fun t => d f (1,t),by fun_prop⟩

structure Neat (d : D Y k) (y : Y) : Prop where
  starts : Starts d
  fitted : Fitted d
  fixes : Fixes d y
  based : ∀ f, Based y (lastMap d f)
  keeps : ∀ f, Based y f → ∀ r t, Rim t → d f (r,t) = y

lemma compress_fixed (h : Compress y k) (f : C(S k,Y)) (hf : Based y f) :
    ∃ H : f.Homotopy (ContinuousMap.const _ y),
      (∀ r t, Rim t → H (r,t) = y) ∧ (f = ContinuousMap.const _ y → ∀ r t, H (r,t) = y) := by
  by_cases he : f = ContinuousMap.const _ y
  · subst f
    exact ⟨.refl _,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨H,h₀,h₁,hb⟩ := h f hf
  exact ⟨⟨H,h₀,h₁⟩,hb,fun e => (he e).elim⟩

def deform {d : D Y k} (h : Starts d) (f : C(S k,Y)) :
    f.Homotopy (lastMap d f) := ⟨d f,h f,fun _ => rfl⟩

lemma flatten {d : D Y k} (hd : Neat d y) (h : Compress y k) :
    ∃ a : D Y k, Starts a ∧ Fitted a ∧ Fixes a y ∧ ∀ f t, a f (1,t) = y := by
  choose H hH using fun f => compress_fixed h _ (hd.based f)
  let J := fun f => (deform hd.starts f).trans (H f)
  refine ⟨fun f => (J f).toContinuousMap,fun f t => (J f).apply_zero t,?_,?_,
    fun f t => (J f).apply_one t⟩
  · intro f i j s t e r
    by_cases h : i = j
    · subst j
      rw [insert_injective i e]
    have hs := rim_other (show (insert i s).val j = 0 by rw [e,insert_zero]) (Ne.symm h)
    have ht := rim_other (show (insert j t).val i = 0 by rw [←e,insert_zero]) h
    change J _ (r,s) = J _ (r,t)
    unfold J
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    dsimp only
    split
    · exact hd.fitted f i j s t e _
    exact ((hH _).1 _ s hs).trans ((hH _).1 _ t ht).symm
  intro r t
  change J _ (r,t) = y
  unfold J
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hd.fixes _ _
  exact (hH _).2 (ContinuousMap.ext fun s => hd.fixes 1 s) _ _

lemma neat (h : ∀ i < k, Compress y i) : ∃ d : D Y k, Neat d y := by
  induction k with
  | zero =>
    refine ⟨fun f => ⟨fun p => f p.2,by fun_prop⟩,fun _ _ => rfl,?_,fun _ _ => rfl,
      fun _ t ht => (rim_empty t ht).elim,fun _ _ _ t ht => (rim_empty t ht).elim⟩
    intro f i j s t e r
    exact congrArg f e
  | succ k ih =>
    obtain ⟨d,hd⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨a,ha,hf,hc,he⟩ := flatten hd (h k k.lt_succ_self)
    have hr := extend_respects ha hf
    refine ⟨extend ha hf,extend_starts ha hf,hr.fitted,extend_fixes ha hf hc,?_,?_⟩
    · intro f t ht
      obtain ⟨i,u,rfl⟩ := rim_insert ht
      exact (hr _ i 1 u).trans (he _ u)
    intro f hb r t ht
    obtain ⟨i,u,rfl⟩ := rim_insert ht
    have ec : face i f = ContinuousMap.const _ y :=
      ContinuousMap.ext fun z => hb (insert i z) ⟨i,insert_zero _ _⟩
    rw [hr,ec]
    exact hc r u

lemma compatible_top {d : D Y k} (hd : Neat d y)
    (f : C(S (k+1),Y)) : ∃ g : C(S (k+1),Y), ∀ i, face i g = lastMap d (face i f) :=
  ⟨lastMap (extend hd.starts hd.fitted) f,fun i =>
    ContinuousMap.ext fun s => extend_respects hd.starts hd.fitted f i 1 s⟩

end Prism

end FiniteOrderTools.Hur
