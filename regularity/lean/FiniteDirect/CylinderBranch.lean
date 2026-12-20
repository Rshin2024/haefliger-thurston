import FiniteDirect.CylinderSheetDefs
import FiniteDirect.RecoveryBranch
import FiniteDirect.BoxChange

/-! # Exact recovery on a selected, possibly nonactive, branch -/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}
    {c : Bool} {x : Edge k} {p : Patch n m} {i j : IX m}

def cpoint (c : Bool) (a : Edge k × Model n) : Space k × Model n :=
  ((coord (inc c a.1)),a.2)

omit [FiniteDirect.Regularity] in
lemma cpoint_cont (c : Bool) : Continuous (cpoint (n:=n) (k:=k) c) :=
  ((coord_cont _).comp ((inc c).continuous.comp continuous_fst)).prodMk continuous_snd

lemma branch_switch (fit : p.Fits b (inc c x))
    (hi : (inc c x) ∈ b.L i) (hj : (inc c x) ∈ b.L j) :
    Shows (d.pull (inc c)) i j (p.switch i j) x := by
  have m := fit.includes i hi
  have l := fit.includes j hj
  have e := fit.read m
  have h : d.v i (inc c x) ∈ (p.switch i j).map.source :=
    e ▸ fit.valid.domain i j
  refine ⟨h,?_⟩
  change d.a i j (inc c x) = germ _ (d.v i (inc c x)) _
  exact (fit.edge_eq m l).symm.trans ((fit.valid.arrow i j).trans
    (germ_eq.mpr ⟨e,EventuallyEq.rfl⟩))

def candidate (c : Bool) (t : Lift u d b) (p : Patch n m) (i : IX m)
    (a : Edge k × Model n) : Model n := (p.g i).map.symm (t.φ i (cpoint c a))

lemma candidate_value (t : Lift u d b) (fit : p.Fits b (inc c x))
    (hi : (inc c x) ∈ b.L i) : candidate c t p i (x,0) = d.v p.anchor (inc c x) := by
  have h : t.φ i ((coord (inc c x)),0) = d.v i (inc c x) := t.value c i x hi
  unfold candidate cpoint
  dsimp only
  rw [h,← fit.read_label (fit.includes i hi)]
  exact (p.g i).map.left_inv (fit.dom i)

lemma candidate_cont (t : Lift u d b) (fit : p.Fits b (inc c x))
    (hi : (inc c x) ∈ b.L i) : ContinuousAt (candidate c t p i) (x,0) := by
  have h : t.φ i (cpoint c (x,0)) = d.v i (inc c x) := t.value c i x hi
  have dom : t.φ i (cpoint c (x,0)) ∈ (p.g i).map.target := by
    rw [h,← fit.read_label (fit.includes i hi)]
    exact (p.g i).map.map_source (fit.dom i)
  exact ((p.g i).map.symm.continuousAt dom).comp (f:=t.φ i ∘ cpoint c)
    ((t.smooth i).continuous.comp (cpoint_cont c)).continuousAt

lemma candidate_reads (t : Lift u d b) (fit : p.Fits b (inc c x))
    (hi : (inc c x) ∈ b.L i) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0), ∀ j, (inc c x) ∈ b.L j →
      (p.g j).map (candidate c t p i a) = t.φ j (cpoint c a) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : (inc c x) ∈ b.L j
  · have hs := t.change c i j x hi hj (p.switch i j) (branch_switch fit hi hj)
    exact hs.mono fun a ha _ => ha.2
  · exact Eventually.of_forall fun _ h => False.elim (hj h)

/-- The transition for the variable coefficients only uses the finitely
many labels that were already active at the center. -/
lemma candidate_forward (t : Lift u d b) (fit : p.Fits b (inc c x)) (hi : (inc c x) ∈ b.L i)
    {A : Space k → Param n m} (hp : ∀ y : X k, b.Permitted y (A (coord y))) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0),
      p.F.map ((A (coord (inc c a.1))).1,candidate c t p i a) = mixture t A (cpoint c a) := by
  have hc : Continuous (fun a : Edge k × Model n => (inc c a.1)) :=
    (inc c).continuous.comp continuous_fst
  filter_upwards [candidate_reads t fit hi, (hc.tendsto (x,0)).eventually (b.near (inc c x))]
    with a ha hn
  rw [p.law]
  refine Prod.ext rfl ?_
  dsimp only [blend,mixture]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change (A (coord (inc c a.1))).1 j ((p.g j).map (candidate c t p i a)) =
    (A (coord (inc c a.1))).1 j (t.φ j (cpoint c a))
  by_cases hj : (inc c a.1) ∈ b.L j
  · rw [ha _ (hn j hj)]
  · rw [hp (inc c a.1) _ hj]
    rfl

lemma candidate_back (t : Lift u d b) (D : Registry b)
    (A : Space k → Param n m)
    (ha : Continuous A) (hp : ∀ x : X k, b.Permitted x (A (coord x)))
    (hb : Branch D A) (hi : (inc c x) ∈ b.L i) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0),
      (D.patch (inc c x)).read i (mixture t A (cpoint c a)) = t.φ i (cpoint c a) := by
  let p := D.patch (inc c x)
  have fit : p.Fits b (inc c x) := D.fits_here (inc c x)
  have hfst : Continuous (fun a : Edge k × Model n => (A (coord (inc c a.1))).1) :=
    (ha.comp (cpoint_cont c).fst).fst
  have hboth : ContinuousAt (fun a : Edge k × Model n =>
      ((A (coord (inc c a.1))).1,candidate c t p i a)) (x,0) :=
    hfst.continuousAt.prodMk (candidate_cont t fit hi)
  have he : ((A (coord (inc c x))).1,candidate c t p i (x,0)) ∈ p.F.map.source := by
    rw [candidate_value t fit hi]
    exact hb c x
  filter_upwards [hboth.eventually (p.F.map.open_source.eventually_mem he),
    candidate_forward t fit hi hp, candidate_reads t fit hi] with a hm e h
  change p.read i (mixture t A (cpoint c a)) = _
  rw [←e,Patch.read,Patch.root,p.F.map.left_inv hm]
  exact h i hi

theorem read_of_mixture (t : Lift u d b) (D : Registry b)
    (A : Space k → Param n m)
    (ha : Continuous A) (hp : ∀ x : X k, b.Permitted x (A (coord x)))
    (hb : Branch D A) (F : Space k × Model n → Param n m)
    (he : ∀ c (y : Edge k), ∀ z : Model n, F (coord (inc c y),z) = mixture t A (coord (inc c y),z)) :
    ∀ c a (x : Edge k), (inc c x) ∈ interior (b.L a) → Reads (u c) (endview ((D.patch (inc c x)).read a ∘ F) c) x := by
  intro c a x hx
  have act := interior_subset hx
  refine reads_congr (t.reads c a x act) ?_
  filter_upwards [candidate_back t D A ha hp hb act] with p eq
  change (D.patch (inc c x)).read a (F (cpoint c p)) = t.φ a (cpoint c p)
  rw [show F (cpoint c p) = mixture t A (cpoint c p) from he c p.1 p.2]
  exact eq

end FiniteDirect.Recovery.Cylinder
