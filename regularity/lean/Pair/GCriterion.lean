import Pair.GMerge

/-! # The exact extension and homotopy tests below the first nonzero degree -/
noncomputable section
namespace HTPair.G
open scoped Topology
variable {n r k : ℕ} [Nontrivial (Fin k)]

theorem Facts.through (t : Facts n r k) (x : Fiber n r) (N : ℕ) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (Fiber n r) x)) ↔ N < k := by
  constructor
  · intro h
    exact lt_of_not_ge (fun he => not_subsingleton_iff_nontrivial.mpr
      (t.first x).2.1 (h k he))
  exact fun h i hi => (t.first x).1 i (hi.trans_lt h)

theorem Facts.extension (t : Facts n r k) (hn : 0 < n) (N : ℕ) :
    (∀ i : ℕ, i ≤ N → ∀ f : C(Round i, Fiber n r), Extends f) ↔ N < k := by
  constructor
  · intro h
    obtain ⟨F,_,ne⟩ := t.spheres
    exact lt_of_not_ge (fun he => ne (fun _ => false) (h k he _))
  · intro h
    exact HTEndpoint.round_of_through n r N hn (fun x => (t.through x N).mpr h)

theorem Facts.nonextension (t : Facts n r k) :
    ∃ f : C(Round k, Fiber n r), ¬ Extends f := by
  obtain ⟨F,_,ne⟩ := t.spheres
  exact ⟨F (fun _ => false),ne _⟩

end HTPair.G
