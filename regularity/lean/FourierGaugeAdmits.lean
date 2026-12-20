import FourierGaugeCluster
/-!
# A quantitative extension test for the barycentric simplex of a family
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower.Mix

abbrev Plots (ι : Type) [Fintype ι] (X : Type) := Diagram.Family (Diagram.Torus.actionOf ι) X

def Tracks (F : Plots ι X) (v : Fin (m+1)→X) (g : Point m→Lifts ι) :=
  ∀ (t : Point m) (x : Space ι), F.value (Diagram.Bary.ofWeights v t) (project x) =
    project (action (g t) x)

structure Admits (γ : Setup ι) (k : ℕ) (F : Plots ι X) : Prop where
  faces : γ.cloud k (Set.range F.vertex)
  blends : ∀ {m : ℕ} (v : Fin (m+1) → X) (a : X), ∃ g : Point m→Lifts ι,
    Tracks F v g ∧ (∀ t, Actor γ.sym (γ.rates k) (g t)) ∧
    Varies γ.scale ((γ.rates k).joint m) g (pick (F.vertex a))

lemma Varies.mono {u : Point m→Lifts ι} (h : Varies d A u g) (hd : 0≤d)
    (b : ∀ r, A r≤B r) : Varies d B u g := Extension.mono h hd b

lemma Varies.blend {u : Point m→Lifts ι} {v : Fin (m+1)→Point m→Lifts ι}
    (h : ∀ i, Varies d A (v i) g)
    (e : ∀ t, action (u t)=linear (fun i => v i t) t) :
    Varies d (fun r => affineCost m r (A r)) u g := by
  have q := Extension.barycentric (v:=fun i t => action (v i t)-action g) h
  have eq : (fun t => action (u t)-action g) =
      (fun (t : Point m) (x : Space ι) => mix (fun i => (action (v i t)-action g) x) t.val) := by
    funext t x
    simp only [e,Pi.sub_apply,linear,mix_sub,mix_const]
  rw [Varies,eq];exact q

lemma Admits.visible {F : Plots ι X} (h : Admits γ k F) (a b : X) :
    Pair γ.sym (γ.rates k) γ.scale (F.vertex a) (F.vertex b) :=
  h.faces _ ⟨_,rfl⟩ _ ⟨_,rfl⟩

lemma Admits.weak {F : Plots ι X} (h : Admits γ k F) (e : k≤j) : Admits γ j F := by
  have u := γ.initial.mono e
  refine ⟨fun _ a _ b => (h.faces _ a _ b).up u γ.nonneg,?_⟩
  intro m v a
  obtain ⟨g,f,hg,b⟩ := h.blends v a
  exact ⟨g,f,fun t => (hg t).up u,b.mono γ.nonneg (u.joint _)⟩

lemma unit (γ : Setup ι) (k : ℕ) :
    Admits γ k (Diagram.Family.point (Diagram.Torus.actionOf ι) Unit 1) := by
  constructor
  · rintro _ ⟨_,rfl⟩ _ ⟨_,rfl⟩
    exact Pair.one _ _ γ.nonneg
  · intro m v a
    refine ⟨fun _ => 1,fun _ _ => rfl,fun _ => Actor.one ..,?_⟩
    change Varies _ _ _ (pick (1:Actual ι))
    rw [pick_one,Varies]
    simp only [sub_self]
    exact Extension.zero γ.nonneg ((γ.rates k).ja m)


end HaefligerThurston.Fourier.Gauge
