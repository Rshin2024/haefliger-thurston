import HigherRealBarPrism

/-!
# Restriction to a normal subgroup

A set-theoretic section gives an equivariant retraction onto the kernel.
By the prism homotopy, a kernel-invariant cocycle bounds equivariantly
if its restriction does. We can also preserve vanishing along a section.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous

variable {N G Q A X : Type} [Group N] [Group G] [Group Q] [AddCommGroup A] {n : ℕ}

def L (g x : G) := g*x

def Inv (f : C G A n) : Prop := ∀ g : G, pull (L g) f = f

def Exact (f : C G A (n+1)) : Prop := ∃ b : C G A n, Inv b ∧ δ b = f

def Acyclic (G A : Type) [Group G] [AddCommGroup A] (k : ℕ) : Prop :=
  ∀ f : C G A (k+1), Inv f → δ f = 0 → Exact f

def OnZero (S : Set X) (f : C X A n) : Prop := ∀ v, (∀ i, v i ∈ S) → f v = 0

lemma Inv.pull {f : C G A n} (h : Inv f) (j : N →* G) : Inv (Homogeneous.pull j f) := by
  intro g
  rw [pull_pull, show (j ∘ L g) = (L (j g) ∘ j) from funext fun _ => map_mul _ _ _,
    ← pull_pull, h]

lemma Inv.sub {f g : C G A n} (h : Inv f) (k : Inv g) : Inv (f-g) :=
  fun x => by rw [map_sub,h,k]

lemma Inv.add {f g : C G A n} (h : Inv f) (k : Inv g) : Inv (f+g) :=
  fun x => by rw [map_add,h,k]

lemma Exact.pull {f : C G A (n+1)} (h : Exact f) (j : N →* G) : Exact (Homogeneous.pull j f) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,hb.pull j,δ_pull _ _⟩

lemma Exact.add {f g : C G A (n+1)} (h : Exact f) (k : Exact g) : Exact (f+g) := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := k
  exact ⟨_,hb.add hc,map_add _ _ _⟩

lemma Exact.sub {f g : C G A (n+1)} (h : Exact f) (k : Exact g) : Exact (f-g) := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := k
  exact ⟨_,hb.sub hc,map_sub _ _ _⟩

lemma Exact.zero : Exact (0 : C G A (n+1)) := ⟨0, fun _ => map_zero _,map_zero _⟩

structure Extension (N G Q : Type) [Group N] [Group G] [Group Q] where
  j : N →* G
  p : G →* Q
  s : Q → G
  inj : Function.Injective j
  ps : ∀ x, p (s x) = x
  ker : ∀ g, p g = 1 ↔ ∃ n, j n = g

namespace Extension

variable (E : Extension N G Q)

lemma pj (a : N) : E.p (E.j a) = 1 := (E.ker _).mpr ⟨_,rfl⟩

lemma pL (a : N) : E.p ∘ L (E.j a) = E.p := by
  ext x; simp [L, E.pj]

lemma diff (g h : G) (hh : E.p g = E.p h) : ∃ a : N, E.j a * h = g := by
  obtain ⟨a,ha⟩ := (E.ker (g*h⁻¹)).mp (by simp [hh])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

def ret (g : G) : N := (E.diff g (E.s (E.p g)) (E.ps _).symm).choose

lemma ret_eq (g : G) : E.j (E.ret g) * E.s (E.p g) = g :=
  (E.diff g (E.s (E.p g)) (E.ps _).symm).choose_spec

lemma ret_L (a : N) : E.ret ∘ L (E.j a) = L a ∘ E.ret := by
  ext g
  apply E.inj
  apply mul_right_cancel (b := E.s (E.p g))
  simp only [Function.comp_apply,L,map_mul,mul_assoc,E.ret_eq]
  have h := E.ret_eq (E.j a * g)
  rwa [map_mul,E.pj,one_mul] at h

def KernelInv (f : C G A n) : Prop := ∀ a : N, pull (L (E.j a)) f = f

lemma KernelInv.restrict {E : Extension N G Q} {f : C G A n}
    (h : E.KernelInv f) : Inv (pull E.j f) := by
  intro a; rw [pull_pull, show E.j ∘ L a = L (E.j a) ∘ E.j from funext fun _ => map_mul _ _ _,
    ← pull_pull, h]

lemma extend (f : C G A (n+1)) (hf : E.KernelInv f) (hd : δ f = 0)
    (h : Exact (pull E.j f)) : ∃ b : C G A n, E.KernelInv b ∧ δ b = f := by
  obtain ⟨b, hb, hd'⟩ := h
  let u := E.j ∘ E.ret
  refine ⟨prism u id n f + pull E.ret b, ?_, ?_⟩
  · intro a
    have hu : L (E.j a) ∘ u = u ∘ L (E.j a) := by
      unfold u
      rw [Function.comp_assoc, E.ret_L]
      exact funext fun _ => (map_mul _ _ _).symm
    rw [map_add, prism_natural u id _ _ hu rfl, hf,
      pull_pull, E.ret_L, ← pull_pull, hb]
  · have hp := prism_identity u id f
    rw [hd,prism_zero,zero_add,pull_id] at hp
    rw [map_add,hp,δ_pull,hd',pull_pull,sub_add_cancel]

/-- In the split case, the side condition can be vanishing on the image
of a homomorphic section. The empty side works for every extension. -/
structure Side (S : Set G) : Prop where
  includes : S.Nonempty → ∀ q, E.s q ∈ S
  retract : ∀ g ∈ S, E.s (E.p g) = g
  stable : ∀ q g, g ∈ S → (E.s q)⁻¹*g ∈ S

lemma empty : E.Side ∅ := ⟨by simp,by simp, by simp⟩

lemma extend_relative {S : Set G} (hS : E.Side S)
    (f : C G A (n+2)) (hf : E.KernelInv f) (hd : δ f = 0)
    (h : Exact (pull E.j f)) (hr : OnZero S f) :
    ∃ b : C G A (n+1), E.KernelInv b ∧ δ b = f ∧ OnZero S b := by
  obtain ⟨b,hb,hb'⟩ := E.extend f hf hd h
  by_cases hs : S.Nonempty
  · let r := E.s ∘ E.p
    have hz : pull r f = 0 := funext fun v => hr _ fun i => hS.includes hs _
    refine ⟨b - pull r b, ?_, by rw [map_sub,δ_pull,hb',hz,sub_zero], ?_⟩
    · intro a
      rw [map_sub,hb,pull_pull,show r ∘ L (E.j a) = r by
        unfold r; rw [Function.comp_assoc, E.pL]]
    · intro v hv
      have he : r ∘ v = v := by
        ext i
        exact hS.retract _ (hv i)
      rw [Pi.sub_apply,pull_apply,he,sub_self]
  · exact ⟨b,hb,hb',fun v h => (hs ⟨_,h 0⟩).elim⟩

end Extension
end HaefligerThurston.Homogeneous
