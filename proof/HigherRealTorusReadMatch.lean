import HigherRealTorusRead

/-! The fixed list readouts give the four types of entrywise match
needed for the matrix pass. Products and inverses are computed in the
actual group and the estimates identify their selected lifts. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Phase
open TorusJets.Precision (vars_per)
open Evaluation.Slots.Arity (Selection)

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Scene Ω]
  {n m j r d : ℕ} {a : Ω → Fin r → Actual ι}
  {P : TorusJets.Precision} {B C : P.Level}

namespace Covered

lemma original (h : Covered P.d a) (B : P.Level) (hn : n ≤ B.N) (ht : B.N ≤ P.T)
    (i : Fin r) :
    Joint n (fun x => a x i)
      (shown n a (B.input (standard ι) r (P.tuple (standard ι) r i))) := by
  let z := B.input (standard ι) r (P.tuple (standard ι) r i)
  have he : NearAt B.N (raw a z) (fun x => Mix.pick (a x i)) := by
    obtain ⟨L,δ,c,e,hc,t⟩ := Batch.original (ι:=ι) B ht i
    refine ⟨c,hc,?_⟩
    filter_upwards [h.low L zero_lt_one,small_clock (Ω:=Ω) e] with x hl hx
    have hw := t (clock x) hx (scaled P.d (clock x) (a x)) hl
    rw [scaled_actual] at hw
    exact hw
  refine ⟨(h i).weaken (Nat.zero_le _),h.mark n z,?_⟩
  exact ((he.weaken hn).symm.trans (h.smooth n z)).congr
    (Eventually.of_forall fun _ => rfl) ((h.pick n z).mono fun _ e => e.symm)

lemma product (h : Covered P.d a) (hn : n ≤ B.N) (u v : B.G (standard ι) r) :
    Joint n (shown n a (u*v)) (fun x => shown n a u x * shown n a v x) := by
  have he : NearAt B.N (raw a (u*v)) (fun x => raw a u x * raw a v x) := by
    obtain ⟨L,δ,c,e,hc,t⟩ := Batch.product u v
    refine ⟨c,hc,?_⟩
    filter_upwards [h.low L zero_lt_one,small_clock (Ω:=Ω) e] with x hl hx
    exact t (clock x) hx _ hl
  have hk := (h.smooth n u).symm.mul (h.smooth n v).symm (h.managed n u)
  have hg := (h.managed n u).mul (h.managed n v)
  have hp : ∀ᶠ x in stage, Mix.pick (shown n a u x * shown n a v x) =
      cooked n a u x * cooked n a v x :=
    hg.selected (a:=fun x => shown n a u x * shown n a v x)
      (Eventually.of_forall fun x => map_mul _ _ _)
  refine ⟨h.mark n _,(h.mark n u).mul (h.mark n v),?_⟩
  exact ((h.smooth n _).symm.trans ((he.weaken hn).trans hk.symm)).congr
    ((h.pick n _).mono fun _ e => e.symm) (hp.mono fun _ e => e.symm)

omit [DecidableEq ι] in
lemma slot (h : Covered d a) (s : Selection r) : Mark d (fun x => actSlot (a x) s) := by
  cases s with
  | one i => exact h i
  | merge i j => exact (h i).mul (h j)

omit [DecidableEq ι] in
lemma face (h : Covered d a) (s : Fin j → Selection r) :
    Covered d (fun x => actSlot (a x) ∘ s) := fun i => h.slot (s i)

omit [DecidableEq ι] in
lemma true_faces (h : Covered d a) (s : Fin j → Selection r) :
    ∀ᶠ x in stage, (scaled d (clock x) (a x)).Faces
      (scaled d (clock x) (actSlot (a x) ∘ s)) (clock x) d s := by
  apply eventually_all.mpr
  intro i
  cases hi : s i with
  | one t =>
    exact Eventually.of_forall fun x => by
      simp only [scaled_actual,Function.comp_apply,hi,actSlot]
  | merge t u =>
    filter_upwards [(h t).mul_eq (h u)] with x he
    simp only [scaled_actual,Function.comp_apply,hi,actSlot,he,action_mul]

theorem earlier (h : Covered P.d a) (step : B.Later C)
    (hn : n ≤ C.N) (ht : C.N ≤ P.T) (s : Fin j → Selection r)
    (v : B.G (standard ι) j) :
    let w := actSlot (P.tuple (standard ι) r) ∘ s
    Joint n (shown n a (step.step (standard ι) r (B.send (vars_per w) v)))
      (shown n (fun x => actSlot (a x) ∘ s) v) := by
  intro w
  let u := step.step (standard ι) r (B.send (vars_per w) v)
  let f := fun x => actSlot (a x) ∘ s
  have hg : Covered P.d f := h.face s
  have he : NearAt C.N (raw a u) (raw f v) := by
    obtain ⟨L,δ,c,e,hc,t⟩ := Batch.earlier step ht s v
    refine ⟨c,hc,?_⟩
    filter_upwards [h.low L zero_lt_one,small_clock (Ω:=Ω) e,h.true_faces s] with x hl hx hy
    exact t (clock x) hx _ hl _ hy
  refine ⟨h.mark n u,hg.mark n v,?_⟩
  exact ((h.smooth n u).symm.trans ((he.weaken hn).trans (hg.smooth n v))).congr
    ((h.pick n u).mono fun _ e => e.symm) ((hg.pick n v).mono fun _ e => e.symm)

end Covered
end HaefligerThurston.TorusCalc
