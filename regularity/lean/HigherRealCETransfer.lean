import HigherRealCEDecode
import HigherRealDescent

/-!
# From the CE image laws to vanishing

The data are equations on elementary operations, with no hypotheses
about cycles, boundaries, Cartan congruences or ranks.
-/
noncomputable section
namespace HaefligerThurston.Pinned.CE
open Module HaefligerThurston.HigherReal

variable {A L V : Type} [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] [LieRingModule L V] [LieModule A L V]
    {R J S : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    [CommRing S] [Algebra ℚ S] [Algebra A S]
    {i k : ℕ} (slot : J → Fin k) (z : Fin i → S)
    (F : Fin i → L →ₗ[A] Full R J S i k) (C : V →ₗ[A] Full R J S i k)

structure Laws where
  decoder : Full R J S i k →ₗ[A] Chains A L V
  decode : ∀ f v, decoder (ordered F C f v) = pure A f v
  Y : R → J → End A V
  D : R → J → End A V
  Ycomm : ∀ a c, ∀ x : L, ∀ v : V, Y a c ⁅x,v⁆ = ⁅x,Y a c v⁆
  Dcomm : ∀ a c, ∀ x : L, ∀ v : V, D a c ⁅x,v⁆ = ⁅x,D a c v⁆
  Yenc : ∀ a c, ∀ w ∈ grade A L V i, encode F C (changeCoeff L (Y a c) w) =
    Basic.coord a c (encode F C w)
  Denc : ∀ a c, ∀ w ∈ grade A L V i, encode F C (changeCoeff L (D a c) w) =
    Basic.deriv slot a c (encode F C w)
  current : R → R → ℕ → L
  lie : ∀ a b e, ∀ w ∈ grade A L V i, encode F C (diag (current a b e) w) =
    Basic.theta z a b e (encode F C w) +
    ∑ c, Basic.deriv slot b c (Basic.coord a c (encode F C w))

namespace Laws
variable {F C slot z} [Algebra ℚ A]

abbrev image (F : Fin i → L →ₗ[A] Full R J S i k) (C : V →ₗ[A] Full R J S i k)
    (N : Submodule A (Chains A L V)) :=
  (N.map (encode F C)).restrictScalars ℚ

omit [LieRingModule L V] [LieModule A L V] [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] in
lemma stable (N : Submodule A (Chains A L V)) (hn : N ≤ grade A L V i)
    (u : End A V) (T : End S (Full R J S i k))
    (hs : ∀ ⦃w⦄, w ∈ N → changeCoeff L u w ∈ N)
    (he : ∀ w ∈ grade A L V i, encode F C (changeCoeff L u w) = T (encode F C w)) :
    ∀ v ∈ image F C N, T v ∈ image F C N := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨changeCoeff L u w,hs hw,he _ (hn hw)⟩

omit [DecidableEq J] [Fintype R] in
lemma conditions (H : Laws slot z F C) :
    Basic.Conditions slot z (image F C (cycles A L V i))
      (image F C (boundaries A L V i)) := by
  have hz : cycles A L V i ≤ grade A L V i := inf_le_left
  have hb : boundaries A L V i ≤ grade A L V i := chain.trans hz
  refine ⟨?_,fun a c => stable _ hz (H.Y a c) _ (fun _ hv => cycles_change _ (H.Ycomm a c) hv) (H.Yenc a c),
    fun a c => stable _ hb (H.Y a c) _ (fun _ hv => boundaries_change _ (H.Ycomm a c) hv) (H.Yenc a c),
    fun a c => stable _ hz (H.D a c) _ (fun _ hv => cycles_change _ (H.Dcomm a c) hv) (H.Denc a c),
    fun a c => stable _ hb (H.D a c) _ (fun _ hv => boundaries_change _ (H.Dcomm a c) hv) (H.Denc a c),?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨w,chain hw,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩ a b e
    exact ⟨_,diag_boundary (H.current a b e) hw,H.lie a b e _ (hz hw)⟩

theorem exact (H : Laws slot z F C)
    (h : Fintype.card J + i < Fintype.card R) :
    cycles A L V i ≤ boundaries A L V i := by
  intro v hv
  have hm : encode F C v ∈ image F C (cycles A L V i) := ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := H.conditions.exact h hm
  have e := encode_inj F C H.decoder H.decode (chain hw).1 hv.1 he
  exact e ▸ hw

end Laws
end HaefligerThurston.Pinned.CE
