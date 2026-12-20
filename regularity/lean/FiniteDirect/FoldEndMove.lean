import FiniteDirect.Order
import FiniteDirect.FoldEndBase

/-! A spatial homotopy gives a simplicial prism, and it suffices to
squeeze the supports of any prescribed finite set of input simplices. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open scoped Topology unitInterval
open FiniteOrderTools Strip Plaque Filter Set

variable {n k m : ℕ} {R : Region n}

def Clear (u : Germ R k) (x : E n) : Prop :=
  ∀ a : Δ k, Here (rep u) (Plaque.constant n k) a x

lemma clear_open (u : Germ R k) : IsOpen {x | Clear u x} := by
  let G := {z : Spot n k | Here (rep u) (Plaque.constant n k) z.1 z.2}
  have ho : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have he : Continuous (fun p : Spot n k => (p.1,p.1,p.2)) :=
      continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
    exact (he.tendsto z).eventually (eventually_eventually_nhds.mpr hz)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht : (univ : Set (Δ k)) ×ˢ {x} ⊆ G := by
    rintro ⟨a,y⟩ h
    have e : y = x := h.2
    subst y
    exact hx a
  obtain ⟨U,V,_,hv,hu,hx',he⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho ht
  exact mem_of_superset (hv.mem_nhds (hx' (mem_singleton _))) fun y hy a =>
    he (show (a,y) ∈ U ×ˢ V from ⟨hu (mem_univ _), hy⟩)

lemma clear_all (s : Finset (Germ R k)) :
    ∃ U : Set (E n), IsOpen U ∧ R.B ⊆ U ∧ ∀ u ∈ s, ∀ x ∈ U, Clear u x := by
  let U := ⋂ u : s, {x | Clear u.val x}
  refine ⟨U,isOpen_iInter_of_finite (fun _ => clear_open _),fun x hx => ?_,fun u hu x hx => ?_⟩
  · exact mem_iInter.mpr fun u a => (valid u.val).fixed a x hx
  exact mem_iInter.mp hx ⟨u,hu⟩

namespace Move

variable (P : Move R)

lemma commute (c : V k → Bool) (v : V m → V k) :
    P.travel c ∘ post v = post v ∘ P.travel (c ∘ v) := by
  funext p
  change (stdSimplex.map v p.1,P.f (clock (mark c) (stdSimplex.map v p.1)).val p.2) = _
  rw [clock_comp]
  rfl

lemma travel_start (k : ℕ) : P.travel (m := k) (fun _ => false) = id := by
  funext p
  change (p.1,P.f (clock (constant k false) p.1).val p.2) = p
  rw [clock_false]
  exact Prod.ext rfl (P.start _)

lemma travel_end (p : Spot n k) :
    (P.travel (fun _ => true) p).2 = P.f 1 p.2 := by
  change P.f (clock (constant k true) p.1).val p.2 = _
  rw [clock_true]
  rfl

variable (hK : IsCompact R.K) (hB : R.B ⊆ R.K)

def hom : Map ((obj R).prod (Obj.tuples Bool)) (obj R) where
  app z := (P.exists_pull hK hB z.1 z.2).choose
  natural v z := by
    have ht := (P.exists_pull hK hB z.1 z.2).choose_spec
    have hv := (tracks_pull v _).comp ht (post_cont v) (fun _ h => h)
    erw [P.commute z.2 v] at hv
    apply Tracks.unique _ hv
    exact ((P.exists_pull hK hB (pull v z.1) (z.2 ∘ v)).choose_spec).comp
      (tracks_pull v _) (P.travel_cont _) (fun p h => P.maps _ _ h)

lemma hom_start (u : Germ R k) : (P.hom hK hB).app (u,fun _ => false) = u := by
  have h := (P.exists_pull hK hB u (fun _ => false)).choose_spec
  apply h.unique
  rw [travel_start]
  exact Tracks.refl _

lemma hom_end (u : Germ R k) (h : ∀ x ∈ R.K, Clear u (P.f 1 x)) :
    (P.hom hK hB).app (u,fun _ => true) = (obj R).base (zero R 0) k := by
  have he : (obj R).base (zero R 0) k = zero R k :=
    pull_zero R (fun _ => 0)
  rw [he]
  apply (zero_iff _).mpr
  intro a x hx
  have ht := (P.exists_pull hK hB u (fun _ => true)).choose_spec (a,x) hx
  refine ht.horizontal (g := P.f 1) (P.travel_cont _) ?_ (Eventually.of_forall P.travel_end)
  rw [P.travel_end]
  exact h x hx _

end Move

theorem acyclic_by_move (hK : IsCompact R.K) (hB : R.B ⊆ R.K)
    (h : ∀ U : Set (E n), IsOpen U → R.B ⊆ U → ∃ P : Move R, MapsTo (P.f 1) R.K U)
    (N : ℕ) : Acyclic (obj R) N := by
  apply Acyclic.squeeze (zero R 0)
  intro p _ s
  obtain ⟨U,ho,hu,he⟩ := clear_all (R := R) (k := p+1) s
  obtain ⟨P,hp⟩ := h U ho hu
  exact ⟨P.hom hK hB,fun u hsu =>
    ⟨P.hom_start _ _ u,P.hom_end _ _ u (fun x hx => he u hsu _ (hp hx))⟩⟩

end FiniteTransport.Box.Fold
