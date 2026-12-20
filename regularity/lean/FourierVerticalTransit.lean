import FourierVerticalCombine
/-!
# Exact transport of seam germs and arbitrary marked pairs through inverse charts
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

namespace Actor
variable {v : Fin (m+1)→Point r} {w : Fin (m+1)→Point n}
    (u : Actor a X Y r) (i : I)

variable {x y : FinPlot ι m} {z d : Space ι}

lemma inverse_deck (t : Point r) (a : d∈Lattice (standard ι))
    (e : ∀ j∉Y.reserved, d j=0) (z : Space ι) :
    (u.g i t).symm (z+d)=(u.g i t).symm z+d := by
  apply (u.g i t).injective
  rw [u.deck i t _ d a e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma inverse_margin (t : Point r) (z : Space ι) (j : ι) (a : j∈Y.reserved) :
    |(u.g i t).symm z j-z j|≤X.gap-Y.gap := by
  have e := u.margin i t ((u.g i t).symm z) j a
  rwa [Equiv.apply_symm_apply,abs_sub_comm] at e

lemma inverse_value (v : Fin (m+1)→Point r) (x : FinPlot ι m) (s : Point m) (z : Space ι) :
    ((u.applyTo i v x).val s).symm z=
      u.g i (v (Fin.last m)) ((x.val s).symm ((u.g i (bary v s)).symm z)) := by
  rw [u.apply_value];rfl

lemma charts (a : d∈Lattice (standard ι)) (e : ∀ j∉Y.reserved, d j=0)
    (k : ∀ t, Align x.val y.val ((u.g i t).symm z) ((u.g i t).symm z+d)) :
    Align (u.applyTo i v x).val (u.applyTo i v y).val z (z+d) := by
  intro s
  let p := (u.g i (bary v s)).symm z
  let L := u.g i (v (Fin.last m))
  obtain ⟨T,h⟩ := k (bary v s) s
  refine ⟨L*T*L⁻¹,?_⟩
  let f := fun q : Point m × Space ι => (u.g i (bary v q.1)).symm (z+q.2)
  have c : Continuous f := by
    have g : Continuous (bary v) :=
      ((interpolate v).continuous.comp continuous_subtype_val).subtype_mk _
    exact (u.varying_symm i).comp
      ((g.comp continuous_fst).prodMk (continuous_const.add continuous_snd))
  have t : Tendsto (fun q : Point m × Space ι => (q.1,f q-p)) (𝓝 (s,0)) (𝓝 (s,0)) := by
    have w := (continuous_fst.prodMk (c.sub (continuous_const (y:=p)))).continuousAt
      (x:=(s,(0:Space ι)))
    simpa only [f,p,Pi.sub_apply,add_zero,sub_self] using w.tendsto
  filter_upwards [t.eventually h] with q b
  change (x.val q.1).symm (p+(f q-p))=T ((y.val q.1).symm (p+d+(f q-p))) at b
  rw [add_sub_cancel,add_right_comm p d,add_sub_cancel] at b
  rw [inverse_value,inverse_value,add_right_comm z d,u.inverse_deck i _ a e]
  change L ((x.val q.1).symm (f q)) =
    L (T (L.symm (L ((y.val q.1).symm (f q+d)))))
  rw [b,Equiv.symm_apply_apply]

def probe (t : Point r) (z : Space ι) :=
  Graph.Sheet.change Y.anchor X.anchor ((u.g i t).symm z)

variable [Nonempty ι]

lemma executed (hf : Fits X f) (hg : Fits X g)
    (a : d∈Lattice (standard ι)) (e : ∀ j∉Y.reserved, d j=0)
    (k : ∀ t, Align f.val g.val (u.probe i t z)
      (Graph.Sheet.change Y.anchor X.anchor ((u.g i t).symm z+d))) :
    Align (u.execute i hf v w).val (u.execute i hg v w).val z (z+d) := by
  apply u.charts i a e
  intro t
  apply ((developed u.link (hf.pull w)).aligned u.link (hf.pull w) _).trans
  exact (sample_align (k t) w).trans
    ((developed u.link (hg.pull w)).aligned u.link (hg.pull w) _).symm

lemma followed (hf : Fits X f) (hg : Fits X g)
    (k : ∀ t, Align f.val g.val (u.probe i t z) (u.probe i t z)) :
    Align (u.execute i hf v w).val (u.execute i hg v w).val z z := by
  have h := u.executed (v:=v) (w:=w) (z:=z) (d:=0) i hf hg
    (AddSubgroup.zero_mem _) (fun _ _ => rfl) (fun t => by rw [add_zero];exact k t)
  rwa [add_zero] at h

lemma fits (hf : Fits X f) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    Fits Y (u.execute i hf v w) := by
  rintro z y ⟨j,l,rfl,c,a,b⟩
  apply u.executed (d:=along j.val l) i hf hf (along_lattice _ _)
    (fun h e => along_ne (i:=h) (j:=j.val) (fun r => e (r.symm ▸ j.property)) _)
  intro t
  have p : hit X j.val Y.gap z := (show hit Y j.val Y.gap z from ⟨c,a,b⟩).left u.link
  have k : hit X j.val X.gap ((u.g i t).symm z) :=
    (p.move (u.inverse_margin i t z _ j.property)).mono (by linarith)
  rw [change_along]
  exact hf _ _ ((k.change Y).line (u.link.reserve j.property) l)

end Actor

end HaefligerThurston.Fourier.Vertical
