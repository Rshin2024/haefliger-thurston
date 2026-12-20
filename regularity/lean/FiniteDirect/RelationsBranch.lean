import FiniteDirect.RelationsSheetDefs
import FiniteDirect.RecoveryBranch
import FiniteDirect.BoxChange

/-! # Exact recovery on a selected local inverse branch -/
noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι]
    {n m k : ℕ} {B : Board J ι k}
    {u : Family ι n k} {d : FramedCover n m (X B)} {b : Buffer d}
    {c : ι} {x : Edge k} {p : Patch n m} {i j : IX m}

def cpoint (B : Board J ι k) (c : ι) (a : Edge k × Model n) : Space J ι k × Model n :=
  ((coord (inc B c a.1)),a.2)

omit [FiniteDirect.Regularity] [Fintype J] [Fintype ι] in
lemma cpoint_cont (c : ι) : Continuous (cpoint (n:=n) (k:=k) B c) :=
  ((coord_cont B).comp ((inc B c).continuous.comp continuous_fst)).prodMk continuous_snd

omit [Fintype J] [Fintype ι] in
lemma branch_switch (fit : p.Fits b (inc B c x))
    (hi : (inc B c x) ∈ b.L i) (hj : (inc B c x) ∈ b.L j) :
    Shows (d.pull (inc B c)) i j (p.switch i j) x := by
  have m := fit.includes i hi
  have l := fit.includes j hj
  have e := fit.read m
  have h : d.v i (inc B c x) ∈ (p.switch i j).map.source :=
    e ▸ fit.valid.domain i j
  refine ⟨h,?_⟩
  change d.a i j (inc B c x) = germ _ (d.v i (inc B c x)) _
  exact (fit.edge_eq m l).symm.trans ((fit.valid.arrow i j).trans
    (germ_eq.mpr ⟨e,EventuallyEq.rfl⟩))

def candidate (c : ι) (t : Lift B u d b) (p : Patch n m) (i : IX m)
    (a : Edge k × Model n) : Model n := (p.g i).map.symm (t.φ i (cpoint B c a))

lemma candidate_value (t : Lift B u d b) (fit : p.Fits b (inc B c x))
    (hi : (inc B c x) ∈ b.L i) : candidate c t p i (x,0) = d.v p.anchor (inc B c x) := by
  have h : t.φ i ((coord (inc B c x)),0) = d.v i (inc B c x) := t.value c i x hi
  unfold candidate cpoint
  dsimp only
  rw [h,← fit.read_label (fit.includes i hi)]
  exact (p.g i).map.left_inv (fit.dom i)

lemma candidate_cont (t : Lift B u d b) (fit : p.Fits b (inc B c x))
    (hi : (inc B c x) ∈ b.L i) : ContinuousAt (candidate c t p i) (x,0) := by
  have h : t.φ i (cpoint B c (x,0)) = d.v i (inc B c x) := t.value c i x hi
  have dom : t.φ i (cpoint B c (x,0)) ∈ (p.g i).map.target := by
    rw [h,← fit.read_label (fit.includes i hi)]
    exact (p.g i).map.map_source (fit.dom i)
  exact ((p.g i).map.symm.continuousAt dom).comp (f:=t.φ i ∘ cpoint B c)
    ((t.smooth i).continuous.comp (cpoint_cont (B:=B) c)).continuousAt

lemma candidate_reads (t : Lift B u d b) (fit : p.Fits b (inc B c x))
    (hi : (inc B c x) ∈ b.L i) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0), ∀ j, (inc B c x) ∈ b.L j →
      (p.g j).map (candidate c t p i a) = t.φ j (cpoint B c a) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : (inc B c x) ∈ b.L j
  · have hs := t.change c i j x hi hj (p.switch i j) (branch_switch fit hi hj)
    exact hs.mono fun a ha _ => ha.2
  · exact Eventually.of_forall fun _ h => False.elim (hj h)

/-- The transition for the variable coefficients only uses the finitely
many labels that were already active at the center. -/
lemma candidate_forward (t : Lift B u d b) (fit : p.Fits b (inc B c x)) (hi : (inc B c x) ∈ b.L i)
    {A : Space J ι k → Param n m} (hp : ∀ y : X B, b.Permitted y (A (coord y))) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0),
      p.F.map ((A (coord (inc B c a.1))).1,candidate c t p i a) = mixture t A (cpoint B c a) := by
  have hc : Continuous (fun a : Edge k × Model n => (inc B c a.1)) :=
    (inc B c).continuous.comp continuous_fst
  filter_upwards [candidate_reads t fit hi, (hc.tendsto (x,0)).eventually (b.near (inc B c x))]
    with a ha hn
  rw [p.law]
  refine Prod.ext rfl ?_
  dsimp only [blend,mixture]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change (A (coord (inc B c a.1))).1 j ((p.g j).map (candidate c t p i a)) =
    (A (coord (inc B c a.1))).1 j (t.φ j (cpoint B c a))
  by_cases hj : (inc B c a.1) ∈ b.L j
  · rw [ha _ (hn j hj)]
  · rw [hp (inc B c a.1) _ hj]
    rfl

lemma candidate_back (t : Lift B u d b) (D : Registry b)
    (A : Space J ι k → Param n m)
    (ha : Continuous A) (hp : ∀ x : X B, b.Permitted x (A (coord x)))
    (hb : Branch D A) (hi : (inc B c x) ∈ b.L i) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0),
      (D.patch (inc B c x)).read i (mixture t A (cpoint B c a)) = t.φ i (cpoint B c a) := by
  let p := D.patch (inc B c x)
  have fit : p.Fits b (inc B c x) := D.fits_here (inc B c x)
  have hfst : Continuous (fun a : Edge k × Model n => (A (coord (inc B c a.1))).1) :=
    (ha.comp (cpoint_cont (B:=B) c).fst).fst
  have hboth : ContinuousAt (fun a : Edge k × Model n =>
      ((A (coord (inc B c a.1))).1,candidate c t p i a)) (x,0) :=
    hfst.continuousAt.prodMk (candidate_cont t fit hi)
  have he : ((A (coord (inc B c x))).1,candidate c t p i (x,0)) ∈ p.F.map.source := by
    rw [candidate_value t fit hi]
    exact hb c x
  filter_upwards [hboth.eventually (p.F.map.open_source.eventually_mem he),
    candidate_forward t fit hi hp, candidate_reads t fit hi] with a hm e h
  change p.read i (mixture t A (cpoint B c a)) = _
  rw [←e,Patch.read,Patch.root,p.F.map.left_inv hm]
  exact h i hi

theorem read_of_mixture (t : Lift B u d b) (D : Registry b)
    (A : Space J ι k → Param n m)
    (ha : Continuous A) (hp : ∀ x : X B, b.Permitted x (A (coord x)))
    (hb : Branch D A) (F : Space J ι k × Model n → Param n m)
    (he : ∀ c (y : Edge k), ∀ z : Model n, F (coord (inc B c y),z) = mixture t A (coord (inc B c y),z)) :
    ∀ c a (x : Edge k), (inc B c x) ∈ interior (b.L a) → Reads (u c) (endview ((D.patch (inc B c x)).read a ∘ F) c) x := by
  intro c a x hx
  have act := interior_subset hx
  refine reads_congr (t.reads c a x act) ?_
  filter_upwards [candidate_back t D A ha hp hb act] with p eq
  change (D.patch (inc B c x)).read a (F (cpoint B c p)) = t.φ a (cpoint B c p)
  rw [show F (cpoint B c p) = mixture t A (cpoint B c p) from he c p.1 p.2]
  exact eq

end FiniteDirect.Recovery.Relations
