import HigherRealTorusReadMatch

/-! From matches on individual bar entries to all ratios of
homogeneous vertices. The finite products and inverses use the
same selected short lifts. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Phase Prelim

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Scene Ω]
  {n m j d : ℕ} {a b : Ω → Fin j → Actual ι}
  {P : TorusJets.Precision} {B : P.Level}

def goal (ι : Type) [Fintype ι] (r : ℕ) (e : Env) :=
  Pass.cloud ι r e.σ e.r₀ (Pass.high e.K e.C e.σ e.M)

def aim (ι : Type) [Fintype ι] (r m : ℕ) (e : Env) :=
  Pass.pairs (goal ι r e) (e.σ^m)

omit [DecidableEq ι] in
lemma joint_prod (h : ∀ i, Joint n (fun x => a x i) (fun x => b x i))
    (i : Fin (j+1)) :
    Joint n (fun x => Fin.partialProd (a x) i) (fun x => Fin.partialProd (b x) i) := by
  induction i using Fin.induction with
  | zero => simp only [Fin.partialProd_zero];exact Joint.refl _ (Mark.one _)
  | succ i ih => simp only [Fin.partialProd_succ];exact ih.mul (h i)

lemma joint_vertex (h : ∀ i, Joint n (fun x => a x i) (fun x => b x i))
    (i : Fin (j+1)) :
    Joint n (fun x => vertices (a x) i) (fun x => vertices (b x) i) :=
  (joint_prod h i).inv.mul (joint_prod h (Fin.last j))

lemma joint_ratios (h : ∀ i, Joint n (fun x => a x i) (fun x => b x i))
    (u v : Fin (j+1)) :
    Joint n (fun x => vertices (a x) u * (vertices (a x) v)⁻¹)
      (fun x => vertices (b x) u * (vertices (b x) v)⁻¹) :=
  (joint_vertex h u).mul (joint_vertex h v).inv

lemma eventual_close (h : ∀ i, Joint n (fun x => a x i) (fun x => b x i))
    (r : ℕ) (hm : m < 2*n) :
    ∀ᶠ x in stage, Prelim.Close (aim ι r m (env x)) (a x) (b x) := by
  have ht := eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => (joint_ratios h i j).pairs r hm))
  filter_upwards [ht] with x e
  intro u hu v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact e i j

lemma eventual_small (h : Covered 0 a) (r : ℕ) :
    ∀ᶠ x in stage, Prelim.Small (goal ι r (env x)) (a x) := by
  have ht := eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => (joint_ratios (a:=a) (b:=a) (fun t => Joint.refl 0 (h t)) i j).left.cloud r))
  filter_upwards [ht] with x e
  intro u hu v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact e i j

lemma product_match (h : Covered P.d a) (hn : n ≤ B.N)
    (z : Fin (d+1) → B.G (standard ι) j) (s : Fin (d+1)) (i : Fin d) :
    Joint n (shown n a (mergeAt s z i))
      (fun x => mergeAt s (fun k => shown n a (z k) x) i) := by
  rcases lt_trichotomy i.val s.val with hi|hi|hi
  · simp only [mergeAt,Fin.contractNth_apply_of_lt _ _ _ _ hi]
    exact Joint.refl _ (h.mark _ _)
  · simp only [mergeAt,Fin.contractNth_apply_of_eq _ _ _ _ hi]
    exact h.product hn _ _
  · simp only [mergeAt,Fin.contractNth_apply_of_gt _ _ _ _ hi]
    exact Joint.refl _ (h.mark _ _)

end HaefligerThurston.TorusCalc
