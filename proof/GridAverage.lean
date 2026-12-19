import DiagramBary

/-! Convex combinations of finite combinations. -/
noncomputable section
namespace HaefligerThurston.Diagram.Bary
variable {X Y Z I : Type}

def weighted [Fintype I] (v : I → X) (w : I → ℝ) (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i = 1) :
    Bary X where
  eval f := ∑ i, w i * f (v i)
  finite := by
    let e := (Fintype.equivFin I).symm
    refine ⟨_,v ∘ e,⟨w ∘ e,fun i => u _, (Equiv.sum_comp e w).trans s⟩,fun f => ?_⟩
    exact (Equiv.sum_comp e (fun i => w i * f (v i))).symm

def bind (t : Bary X) (g : X → Bary Y) : Bary Y where
  eval f := t.eval fun a => (g a).eval f
  finite := by
    obtain ⟨n,v,w,rfl⟩ := t.by_weights
    choose m z b e using (fun i => (g (v i)).finite)
    let c (p : Σ i, Fin (m i)) := w.val p.1 * (b p.1).val p.2
    let r (p : Σ i, Fin (m i)) := z p.1 p.2
    have u : ∀ i, 0 ≤ c i := fun i => mul_nonneg (w.property.1 _) ((b _).property.1 _)
    have a : ∑ i, c i = 1 := by
      rw [Fintype.sum_sigma]
      simp only [c,←Finset.mul_sum,fun i => (b i).property.2,mul_one,w.property.2]
    have h : (fun f => (ofWeights v w).eval fun x => (g x).eval f) =
        (weighted r c u a).eval := by
      funext f
      dsimp only [weighted,ofWeights]
      rw [Fintype.sum_sigma]
      simp only [e,c,r,Finset.mul_sum,mul_assoc]
    obtain ⟨p,y,b,hb⟩ := (weighted r c u a).finite
    exact ⟨p,y,b,fun f => (congrFun h f).trans (hb f)⟩

def mix (s : Set.Icc (0:ℝ) 1) (x y : Bary X) :=
  bind (weighted (id : Bool → Bool) (fun b => if b then s.val else 1-s.val)
    (by intro b;cases b;exact sub_nonneg.mpr s.property.2;exact s.property.1)
    (by simp)) (fun b => if b then y else x)

lemma mix_eval (s : Set.Icc (0:ℝ) 1) (x y : Bary X) (f : X → ℝ) :
    (mix s x y).eval f = s.val * y.eval f + (1-s.val) * x.eval f := by
  simp only [mix,bind,weighted,Fintype.sum_bool,id_eq,ite_true,
    Bool.false_eq_true,ite_false]

lemma left {s : Set.Icc (0:ℝ) 1} (h : s.val = 0) (x y : Bary X) : mix s x y = x := by
  ext f
  simp [mix_eval,h]

lemma right {s : Set.Icc (0:ℝ) 1} (h : s.val = 1) (x y : Bary X) : mix s x y = y := by
  ext f
  simp [mix_eval,h]

end HaefligerThurston.Diagram.Bary
