import FiniteDirect.ClosedFill

/-! Changing the value on the boundary of a based simplex, through
homotopies which are constant on the boundary at each instant. -/
noncomputable section
namespace FiniteOrderTools.Extension
open scoped Topology unitInterval
open Hur
variable {k n : ℕ} {X : Type} [TopologicalSpace X] {x y : X}

open Prism

lemma path_of_zero (h : Subsingleton (π_ 0 X x)) : PathConnectedSpace X := by
  let e : π_ 0 X x ≃ ZerothHomotopy X := HomotopyGroup.pi0EquivZerothHomotopy
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨e default⟩,e.subsingleton_congr.mp h⟩

def values (f : C(S (k+1),X)) (p : Path y x) : C(Patch k,X) :=
  ⟨Sum.elim f (fun a => p a.2.1),
    continuous_sum_dom.mpr ⟨f.continuous,
      p.continuous.comp (continuous_fst.comp continuous_snd)⟩⟩

lemma agrees {f : C(S (k+1),X)} (h : Based y f) (p : Path y x) :
    Function.FactorsThrough (values f p) (patch k) := by
  intro a b e
  have he := congrArg Subtype.val e
  rcases a with t|⟨i,r,t⟩ <;> rcases b with u|⟨j,s,u⟩
  · exact congrArg f (congrArg Prod.snd he)
  · change (0,t) = (s,insert j u) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (h _ ⟨j,insert_zero _ _⟩).trans p.source.symm
  · change (r,insert i t) = (0,u) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact p.source.trans (h _ ⟨i,insert_zero _ _⟩).symm
  change (r,insert i t) = (s,insert j u) at he
  exact congrArg p (Prod.mk.inj he).1

lemma move {f : C(S k,X)} (hk : 0 < k) (h : Based y f) (p : Path y x) :
    ∃ G : C(I × S k,X), (∀ t, G (0,t) = f t) ∧ ∀ r t, Rim t → G (r,t) = p r := by
  obtain _|k := k
  · exact False.elim (Nat.lt_irrefl _ hk)
  let J := (covers k).lift (values f p) (agrees h p)
  let G := J.comp (retract (k+1))
  have hv (z : Patch k) : G (patch k z).val = values f p z := by
    unfold G
    rw [ContinuousMap.comp_apply,retract_fixed]
    exact ContinuousMap.congr_fun ((covers k).lift_comp (values f p) (agrees h p)) z
  refine ⟨G,fun t => hv (.inl t),?_⟩
  intro r t ht
  obtain ⟨i,z,rfl⟩ := rim_insert ht
  exact hv (.inr (i,r,z))

lemma contract {f : C(S k,X)} (hk : 0 < k) (h : Based y f)
    (h₀ : Subsingleton (π_ 0 X x)) (hₖ : Subsingleton (π_ k X x)) :
    ∃ F : f.Homotopy (ContinuousMap.const _ x),
      ∀ r t u, Rim t → Rim u → F (r,t) = F (r,u) := by
  let := path_of_zero h₀
  let p := PathConnectedSpace.somePath y x
  obtain ⟨G,hg,hb⟩ := move hk h p
  let g : C(S k,X) := ⟨fun t => G (1,t),by fun_prop⟩
  have bg : Based x g := fun t ht => (hb 1 t ht).trans p.target
  obtain ⟨K,a,b,c⟩ := compress_of_subsingleton hₖ g bg
  let u : f.Homotopy g := ⟨G,hg,fun _ => rfl⟩
  let v : g.Homotopy (ContinuousMap.const _ x) := ⟨K,a,b⟩
  refine ⟨u.trans v,?_⟩
  intro r t w ht hw
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  dsimp only
  split
  · exact (hb _ t ht).trans (hb _ w hw).symm
  exact (c _ t ht).trans (c _ w hw).symm

end FiniteOrderTools.Extension
