import FiniteDirect.RecoveryReadChart

/-!
# The germ of the motion over the center of a recovered disk

At every parameter the motion tends to spatial zero and preserves every
active view. One local formula remains valid at neighboring parameters.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur FiniteGerms FiniteGerms.Front
open FiniteTransport Filter Set
open scoped Topology ContDiff

variable {n m k : ℕ} {u : Fin (k+2) → Cell n k}
    {d : FramedCover n m (Disk k)} {b : Buffer d} {D : Registry b}
    {x : Disk k} {i : IX m}

abbrev Inputs (n k : ℕ) := Disk k × Disk k × Model n
abbrev Motion (n k : ℕ) := Inputs n k → Model n

def preserves (f : View n k) (x : Disk k) (T : Motion n k) : Prop :=
  ∀ᶠ p : Inputs n k in 𝓝 (x,x,0),
    f (p.2.1.val,T p) = f (p.1.val,p.2.2)

def formula (f g : View n k) : Motion n k :=
  fun p => g (p.2.1.val,f (p.1.val,p.2.2))

/-- This uniqueness rule works both on the disk and after applying a face. -/
theorem forced_along {α : Type*} {l : Filter α} {f g : View n k}
    {y : Parameters (k+1)} {a : α → Parameters (k+1)} {t q : α → Model n}
    (hg : PairAt f g y 0) (ha : Tendsto a l (𝓝 y)) (ht : Tendsto t l (𝓝 0))
    (he : ∀ᶠ p in l, f (a p,t p) = q p) :
    ∀ᶠ p in l, t p = g (a p,q p) := by
  filter_upwards [(ha.prodMk_nhds ht).eventually hg.left,he] with p h e
  exact h.symm.trans (congrArg (fun v => g (a p,v)) e)

omit [FiniteDirect.Regularity] in
theorem source_tends (x : Disk k) :
    Tendsto (fun p : Inputs n k => (p.1.val,p.2.2))
      (𝓝 (x,x,0)) (𝓝 (x.val,(0 : Model n))) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd).tendsto _

omit [FiniteDirect.Regularity] in
theorem end_tends (x : Disk k) :
    Tendsto (fun p : Inputs n k => p.2.1.val) (𝓝 (x,x,0)) (𝓝 x.val) :=
  (continuous_subtype_val.comp continuous_snd.fst).tendsto _

theorem formula_at {f g : View n k} (hg : PairAt f g x.val 0) :
    Tendsto (formula f g) (𝓝 (x,x,0)) (𝓝 0) ∧ preserves f x (formula f g) := by
  have h : Tendsto (fun p : Inputs n k => (p.2.1.val,f (p.1.val,p.2.2)))
      (𝓝 (x,x,0)) (𝓝 (x.val,f (x.val,0))) :=
    (end_tends x).prodMk_nhds (hg.smooth.self_of_nhds.continuousAt.tendsto.comp (source_tends x))
  have ht := hg.back.self_of_nhds.continuousAt.tendsto.comp h
  rw [hg.cancel] at ht
  exact ⟨ht,h.eventually hg.right⟩

omit [FiniteDirect.Regularity] in
theorem preserve_congr {f g : View n k} {T : Motion n k}
    (ht : Tendsto T (𝓝 (x,x,0)) (𝓝 0)) (hr : preserves f x T)
    (he : ∀ᶠ p : Disk k × Model n in 𝓝 (x,0), f (p.1.val,p.2) = g (p.1.val,p.2)) :
    preserves g x T := by
  have h₀ : Tendsto (fun p : Inputs n k => (p.1,p.2.2)) (𝓝 (x,x,0)) (𝓝 (x,0)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have h₁ : Tendsto (fun p : Inputs n k => (p.2.1,T p)) (𝓝 (x,x,0)) (𝓝 (x,0)) :=
    (continuous_snd.fst.tendsto _).prodMk_nhds ht
  filter_upwards [hr,h₀.eventually he,h₁.eventually he] with p hp hq hu
  exact hu.symm.trans (hp.trans hq)

namespace Sheet

variable (S : Recovery.Sheet u D) {T U : Motion n k}

structure LocalMotion (x : Disk k) (T : Motion n k) : Prop where
  tends : Tendsto T (𝓝 (x,x,0)) (𝓝 0)
  reads : ∀ a, x ∈ interior (b.L a) → preserves (S.view x a) x T

theorem all_views (ht : Tendsto T (𝓝 (x,x,0)) (𝓝 0))
    (hr : preserves (S.view x i) x T) : S.LocalMotion x T := by
  refine ⟨ht,fun j _ => ?_⟩
  have he := S.view_change x i j
  filter_upwards [hr,(source_tends x).eventually he,
    ((end_tends x).prodMk_nhds ht).eventually he] with p hp hq hu
  exact hu.symm.trans ((congrArg ((D.patch x).switch i j).map hp).trans hq)

theorem local_formula (x : Disk k) :
    ∃ T : Motion n k, ∀ᶠ y in 𝓝 x, S.LocalMotion y T := by
  obtain ⟨i,hi⟩ := active_index b x
  obtain ⟨g,hg⟩ := S.view_pair hi
  have ht : Tendsto (fun y : Disk k => (y.val,(0 : Model n))) (𝓝 x) (𝓝 (x.val,0)) :=
    (continuous_subtype_val.prodMk continuous_const).tendsto x
  refine ⟨formula (S.view x i) g,?_⟩
  filter_upwards [ht.eventually hg.near,S.view_agrees x,isOpen_interior.mem_nhds hi]
    with y hp he hy
  have h := formula_at (x:=y) hp
  exact S.all_views h.1 (preserve_congr h.1 h.2 (he i hy))

theorem forced {g : View n k} (hi : x ∈ interior (b.L i))
    (hg : PairAt (S.view x i) g x.val 0) (ht : S.LocalMotion x T) :
    T =ᶠ[𝓝 (x,x,0)] formula (S.view x i) g :=
  forced_along hg (end_tends x) ht.tends (ht.reads i hi)

theorem unique (ht : S.LocalMotion x T) (hu : S.LocalMotion x U) :
    T =ᶠ[𝓝 (x,x,0)] U := by
  obtain ⟨i,hi⟩ := active_index b x
  obtain ⟨g,hg⟩ := S.view_pair hi
  exact (S.forced hi hg ht).trans (S.forced hi hg hu).symm

variable {S} in
theorem LocalMotion.congr (ht : S.LocalMotion x T) (he : T =ᶠ[𝓝 (x,x,0)] U) :
    S.LocalMotion x U := by
  refine ⟨ht.tends.congr' he,fun a ha => ?_⟩
  filter_upwards [he,ht.reads a ha] with p hp h
  rwa [← hp]

end Sheet
end FiniteDirect.Recovery
