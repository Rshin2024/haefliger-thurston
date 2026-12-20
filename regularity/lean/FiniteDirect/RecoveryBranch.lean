import FiniteDirect.RecoverySheetDefs
import FiniteDirect.BoxChange

/-! # Exact recovery on a selected, possibly nonactive, branch -/
noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}
    {x : Edge k} {p : Patch n m} {i j : IX m}

def viewPoint (a : Edge k × Model n) : Parameters (k+1) × Model n :=
  (a.1.val.val,a.2)

omit [FiniteDirect.Regularity] in
lemma viewPoint_cont : Continuous (viewPoint (n:=n) (k:=k)) :=
  ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd

lemma branch_switch (fit : p.Fits b x.val)
    (hi : x.val ∈ b.L i) (hj : x.val ∈ b.L j) :
    Shows (d.pull (here k)) i j (p.switch i j) x := by
  have m := fit.includes i hi
  have l := fit.includes j hj
  have e := fit.read m
  have h : d.v i x.val ∈ (p.switch i j).map.source :=
    e ▸ fit.valid.domain i j
  refine ⟨h,?_⟩
  change d.a i j x.val = germ _ (d.v i x.val) _
  exact (fit.edge_eq m l).symm.trans ((fit.valid.arrow i j).trans
    (germ_eq.mpr ⟨e,EventuallyEq.rfl⟩))

def candidate (t : DiskTrace u d b) (p : Patch n m) (i : IX m)
    (a : Edge k × Model n) : Model n := (p.g i).map.symm (t.φ i (viewPoint a))

lemma candidate_value (t : DiskTrace u d b) (fit : p.Fits b x.val)
    (hi : x.val ∈ b.L i) : candidate t p i (x,0) = d.v p.anchor x.val := by
  have h : t.φ i (x.val.val,0) = d.v i x.val := t.value i x hi
  unfold candidate viewPoint
  dsimp only
  rw [h,← fit.read_label (fit.includes i hi)]
  exact (p.g i).map.left_inv (fit.dom i)

lemma candidate_cont (t : DiskTrace u d b) (fit : p.Fits b x.val)
    (hi : x.val ∈ b.L i) : ContinuousAt (candidate t p i) (x,0) := by
  have h : t.φ i (viewPoint (x,0)) = d.v i x.val := t.value i x hi
  have dom : t.φ i (viewPoint (x,0)) ∈ (p.g i).map.target := by
    rw [h,← fit.read_label (fit.includes i hi)]
    exact (p.g i).map.map_source (fit.dom i)
  exact ((p.g i).map.symm.continuousAt dom).comp (f:=t.φ i ∘ viewPoint)
    ((t.smooth i).continuous.comp viewPoint_cont).continuousAt

lemma candidate_reads (t : DiskTrace u d b) (fit : p.Fits b x.val)
    (hi : x.val ∈ b.L i) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0), ∀ j, x.val ∈ b.L j →
      (p.g j).map (candidate t p i a) = t.φ j (viewPoint a) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : x.val ∈ b.L j
  · have hs := t.change i j x hi hj (p.switch i j) (branch_switch fit hi hj)
    exact hs.mono fun a ha _ => ha.2
  · exact Eventually.of_forall fun _ h => False.elim (hj h)

/-- The transition for the variable coefficients only uses the finitely
many labels that were already active at the center. -/
lemma candidate_forward (t : DiskTrace u d b) (fit : p.Fits b x.val) (hi : x.val ∈ b.L i)
    {A : Parameters (k+1) → Param n m} (hp : ∀ y : Disk k, b.Permitted y (A y.val)) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0),
      p.F.map ((A a.1.val.val).1,candidate t p i a) = mixture t A (viewPoint a) := by
  have c : Continuous (fun a : Edge k × Model n => a.1.val) :=
    continuous_subtype_val.comp continuous_fst
  filter_upwards [candidate_reads t fit hi, (c.tendsto (x,0)).eventually (b.near x.val)]
    with a ha hn
  rw [p.law]
  refine Prod.ext rfl ?_
  dsimp only [blend,mixture]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change (A a.1.val.val).1 j ((p.g j).map (candidate t p i a)) =
    (A a.1.val.val).1 j (t.φ j (viewPoint a))
  by_cases hj : a.1.val ∈ b.L j
  · rw [ha _ (hn j hj)]
  · rw [hp a.1.val _ hj]
    rfl

lemma candidate_back (t : DiskTrace u d b) (D : Registry b)
    (A : Parameters (k+1) → Param n m)
    (ha : Continuous A) (hp : ∀ x : Disk k, b.Permitted x (A x.val))
    (hb : Branch D A) (hi : x.val ∈ b.L i) :
    ∀ᶠ a : Edge k × Model n in 𝓝 (x,0),
      (D.patch x.val).read i (mixture t A (viewPoint a)) = t.φ i (viewPoint a) := by
  let p := D.patch x.val
  have fit : p.Fits b x.val := D.fits_here x.val
  have hfst : Continuous (fun a : Edge k × Model n => (A a.1.val.val).1) :=
    (ha.comp viewPoint_cont.fst).fst
  have hboth : ContinuousAt (fun a : Edge k × Model n =>
      ((A a.1.val.val).1,candidate t p i a)) (x,0) :=
    hfst.continuousAt.prodMk (candidate_cont t fit hi)
  have he : ((A x.val.val).1,candidate t p i (x,0)) ∈ p.F.map.source := by
    rw [candidate_value t fit hi]
    exact hb x
  filter_upwards [hboth.eventually (p.F.map.open_source.eventually_mem he),
    candidate_forward t fit hi hp, candidate_reads t fit hi] with a hm e h
  change p.read i (mixture t A (viewPoint a)) = _
  rw [←e,Patch.read,Patch.root,p.F.map.left_inv hm]
  exact h i hi

/-- Reading first integrals depends only on their joint germs along the boundary. -/
lemma reads_congr {φ ψ : View n k} (h : Reads u φ x)
    (e : ∀ᶠ a : Edge k × Model n in 𝓝 (x,0), ψ (viewPoint a) = φ (viewPoint a)) :
    Reads u ψ x := by
  intro j s hs
  have t : Tendsto (facePoint j) (𝓝 s) (𝓝 x) := by
    rw [← hs]
    exact ((cover k).continuous.comp (continuous_const.prodMk continuous_id)).tendsto _
  have l := tendsto_id (α:=Δ k × Δ k × Model n) (x:=𝓝 (s,s,0))
  have y := Change.tend ((Box.valid (u j)).chart s 0 (Set.mem_singleton 0))
  have g := (t.comp l.snd_nhds.fst_nhds).prodMk_nhds y
  have f := (t.comp l.fst_nhds).prodMk_nhds l.snd_nhds.snd_nhds
  filter_upwards [h j s hs,g.eventually e,f.eventually e] with a h₁ h₂ h₃
  exact h₂.trans (h₁.trans h₃.symm)

theorem read_of_mixture (t : DiskTrace u d b) (D : Registry b)
    (A : Parameters (k+1) → Param n m)
    (ha : Continuous A) (hp : ∀ x : Disk k, b.Permitted x (A x.val))
    (hb : Branch D A) (F : Parameters (k+1) × Model n → Param n m)
    (he : ∀ y : Edge k, ∀ z : Model n, F (y.val.val,z) = mixture t A (y.val.val,z)) :
    ∀ a (x : Edge k), x.val ∈ interior (b.L a) → Reads u ((D.patch x.val).read a ∘ F) x := by
  intro a x hx
  have act := interior_subset hx
  refine reads_congr (t.reads a x act) ?_
  filter_upwards [candidate_back t D A ha hp hb act] with p eq
  rw [Function.comp_apply,show F (viewPoint p) = mixture t A (viewPoint p) from he p.1 p.2]
  exact eq

end FiniteDirect.Recovery
