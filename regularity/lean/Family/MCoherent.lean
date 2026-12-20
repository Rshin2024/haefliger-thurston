import Family.MClass
import Family.MPrism
import FiniteCritical.HurDetection

/-!
# Coherent straightening and transfer of an arbitrary abelian cocycle

The straightening constrains the lower-dimensional faces to the basepoint.
Each side of a simplex prism depends only on its original face.
-/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools FiniteOrderTools.Hur FiniteOrderTools.Hur.Prism
open scoped Topology unitInterval

variable {Y : Type} [TopologicalSpace Y] {y : Y}

theorem coherent {k : ℕ} (low : ∀ i < k+1, Subsingleton (π_ i Y y)) :
    ∃ (a : Prism.D Y k) (d : Prism.D Y (k+1)), Neat d y ∧ Respects d a := by
  obtain ⟨b,hb⟩ := neat (k:=k) (y:=y)
    (fun i hi => compress_of_subsingleton (low i (by omega)))
  obtain ⟨a,ha,hf,hc,he⟩ := flatten hb (compress_of_subsingleton (low k k.lt_succ_self))
  have hr := extend_respects ha hf
  refine ⟨a,extend ha hf,
    ⟨extend_starts ha hf,hr.fitted,extend_fixes ha hf hc,?_,?_⟩,hr⟩
  · intro f t ht
    obtain ⟨i,u,rfl⟩ := rim_insert ht
    exact (hr _ i 1 u).trans (he _ u)
  · intro f h r t ht
    obtain ⟨i,u,rfl⟩ := rim_insert ht
    have ec : face i f = ContinuousMap.const _ y :=
      ContinuousMap.ext fun z => h (Hur.insert i z) ⟨i,insert_zero _ _⟩
    rw [hr,ec]
    exact hc r u

def label {k : ℕ} {d : Prism.D Y k} (hd : Neat d y) (f : C(S k,Y)) :
    Additive (π_ k Y y) :=
  M.classOf ⟨lastMap d f,hd.based f⟩

theorem label_based {k : ℕ} {d : Prism.D Y k} (hd : Neat d y) (f : BasedSimplex k y) :
    label hd f.val = M.classOf f :=
  (classOf_eq.mpr ⟨d f.val,hd.starts f.val,fun _ => rfl,hd.keeps _ f.property⟩).symm

theorem factor_label {m : ℕ} {A : Type} [AddCommGroup A]
    {a : Prism.D Y (m+1)} {d : Prism.D Y (m+2)}
    (hd : Neat d y) (hr : Respects d a) (w : C(S (m+2),Y) → A)
    (hw : ∀ g : C(S (m+3),Y), ∑ i : Fin (m+4), (-1 : ℤ)^i.val • w (face i g) = 0)
    (L : Additive (π_ (m+2) Y y) →+ A)
    (hL : ∀ b : BasedSimplex (m+2) y, w b.val = L (M.classOf b) + w (still (m+2) y).val) :
    ∃ t : C(S (m+1),Y) → A, ∀ f : C(S (m+2),Y), w f = L (label hd f) +
        ∑ i : Fin (m+3), (-1:ℤ)^i.val • t (face i f) := by
  obtain ⟨T,hT⟩ := prism_formula w hw
  let b := w (still (m+2) y).val
  have hb : ∑ i : Fin (m+3), (-1:ℤ)^i.val • b = b := by
    have h : ∑ i : Fin (m+4), (-1:ℤ)^i.val • b = 0 := hw (ContinuousMap.const _ y)
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_zsmul,pow_succ,
      mul_neg_one,neg_smul,Finset.sum_neg_distrib,← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨fun e => b - T (a e),?_⟩
  intro f
  have e₀ : (d f).comp ((ContinuousMap.const _ (0:I)).prodMk (ContinuousMap.id _)) = f :=
    ContinuousMap.ext (hd.starts f)
  have ee (i : Fin (m+3)) :
      (d f).comp ((ContinuousMap.id I).prodMap (Hur.insert i)) = a (face i f) :=
    ContinuousMap.ext fun t => hr f i t.1 t.2
  have H := hT (d f)
  rw [e₀] at H
  simp only [ee] at H
  have h : L (label hd f) + b =
      w f + ∑ i : Fin (m+3), (-1:ℤ)^i.val • T (a (face i f)) :=
    (hL ⟨lastMap d f,hd.based f⟩).symm.trans H
  simp only [smul_sub,Finset.sum_sub_distrib,hb,← add_sub_assoc]
  exact eq_sub_of_add_eq h.symm

end HTFamily.M
