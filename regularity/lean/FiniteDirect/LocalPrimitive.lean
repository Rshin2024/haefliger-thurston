import FiniteDirect.LocalWord

/-! Local triviality of the triangle cocycle from projected replacement
traces and a fixed bounded factorization of small elements. -/

noncomputable section
open Filter
namespace FiniteOrderTools.Local
open FiniteOrderTools.Summation

variable {G A : Type} [Group G] [AddCommGroup A]

namespace Scale
variable (D : Scale G)

structure Splitting where
  w : Word (G → G)
  preserves : ∀ u : ℕ → G, tail u ∈ D.K → D.Allowed w u
  valid : ∀ b, ∃ m, ∀ x ∈ D.U b m, val (rowAt w x) = x

def Splitting.primitive {D : Scale G} (W : D.Splitting) (c : G → G → A) (g : G) : A :=
  central_word c (rowAt W.w g)

variable {D} {c : G → G → A}

theorem Splitting.factor (W : D.Splitting) (h : D.Chart c) (u : ℕ → G)
    (hu : tail u ∈ D.K) :
    ∃ L : Word D.K,
      val L = ⟨tail u,hu⟩ ∧
      central_word h.extensionLaw.c L = tail (fun i => W.primitive c (u i)) := by
  obtain ⟨L,hL,hC⟩ := transfer_word h W.w u (W.preserves _ hu)
  refine ⟨L, Subtype.ext (hL.trans ?_),hC⟩
  obtain ⟨b,hb⟩ := D.rapid u hu
  obtain ⟨m,hm⟩ := W.valid b
  apply tail_eq.mpr
  filter_upwards [hb m] with i hi
  exact hm _ hi

theorem Splitting.perfect (W : D.Splitting) (h : D.Chart c) : Perfect D.K := by
  intro x
  obtain ⟨u,hu,rfl⟩ := D.out x
  obtain ⟨w,e,_⟩ := W.factor h u hu
  exact ⟨w,e⟩

theorem Splitting.local_of_primitive (W : D.Splitting) (h : D.Chart c)
    (f : D.K → Tail A) (hf : f 1 = 0)
    (add : ∀ x y, f (x*y) = f x + f y + h.extensionLaw.c x y)
    (b : ℕ) : ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m,
    W.primitive c (x*y) = W.primitive c x + W.primitive c y + c x y := by
  have onseq (u : ℕ → G) (hu : tail u ∈ D.K) :
      f ⟨tail u,hu⟩ = tail (fun i => W.primitive c (u i)) := by
    obtain ⟨L,e,hC⟩ := W.factor h u hu
    exact (congrArg f e.symm).trans ((primitive_word hf add L).trans hC)
  apply D.uniform
  intro x y hx hy
  have hxy : tail (x*y) ∈ D.K := D.K.mul_mem hx hy
  have e := add ⟨tail x,hx⟩ ⟨tail y,hy⟩
  change f ⟨tail (x*y),hxy⟩ = f ⟨tail x,hx⟩ + f ⟨tail y,hy⟩ + tail (fun i => c (x i) (y i)) at e
  rw [onseq _ hxy,onseq _ hx,onseq _ hy] at e
  apply tail_eq.mp
  exact e

theorem Splitting.local_primitive (W : D.Splitting) (h : D.Chart c)
    (F : Type) [Group F] (S : Set (MulAut D.K))
    (traces : ∀ l : Word D.K, val l = 1 → Nonempty (BaseTrace F S l))
    (prisms : ∀ T ∈ S, Nonempty (Prism c T))
    (b : ℕ) : ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m,
    W.primitive c (x*y) = W.primitive c x + W.primitive c y + c x y := by
  obtain ⟨f,hf,add⟩ := h.extensionLaw.primitive_from_moves F S (W.perfect h) traces
    (fun T ht => (prisms T ht).elim (fun P => Prism.lifts h P))
  exact W.local_of_primitive h f hf add b

end Scale
end FiniteOrderTools.Local
