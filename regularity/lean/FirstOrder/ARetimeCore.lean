import FirstOrder.ATime
import FirstOrder.Model

/-! Precomposition of an order-one array with a smooth map of closed simplices.
The two time arguments read the same map, preserving the transport law. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k m : ℕ} {I : Type}

def reRow (u : Row n k) (f : Δ m → Δ k) (F : Parameters m → Parameters k)
    (hF : ContDiff ℝ 1 F) (eF : ∀ a : Δ m, F a.val = (f a).val) : Row n m := by
  refine ⟨fun a b => u.val (f a) (f b), fun _ _ => u.property.identity _ _,
    fun _ _ _ _ => u.property.composition _ _ _ _, ?_, ?_⟩
  · obtain ⟨r,hr⟩ := u.property.support
    exact ⟨r,fun _ _ _ hx => hr _ _ _ hx⟩
  intro a b x
  obtain ⟨V,hV,G,hG,e⟩ := u.property.smooth (f a) (f b) x
  let P := fun q : Parameters m × Parameters m × E n => (F q.1,F q.2.1,q.2.2)
  have hP : ContDiff ℝ FiniteDirect.order P :=
    (hF.comp contDiff_fst).prodMk ((hF.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  refine ⟨P ⁻¹' V,hP.continuous.continuousAt.preimage_mem_nhds ?_,G ∘ P,
    hG.comp hP.contDiffOn (fun _ hx => hx),?_⟩
  · simpa only [P,eF] using hV
  intro s t y hy
  change (F s.val,F t.val,y) ∈ V at hy
  change G (F s.val,F t.val,y) = u.val (f s) (f t) y
  rw [eF,eF] at hy ⊢
  exact e (f s) (f t) y hy

def reArr (u : Arr n I k) (f : Δ m → Δ k) (F : Parameters m → Parameters k)
    (hF : ContDiff ℝ 1 F) (eF : ∀ a : Δ m, F a.val = (f a).val) : Arr n I m :=
  ⟨fun i => reRow (u.val i) f F hF eF, fun ε h =>
    (u.property ε h).mono fun _ hi a b x => hi (f a) (f b) x⟩

def retime (u : Arr n I k) : Arr n I k :=
  reArr u rho (fun s => (R k s).val) (R_smooth k) (fun _ => rfl)

theorem retime_apply (u : Arr n I k) (i : I) (a b : Δ k) (x : E n) :
    ((retime u).val i).val a b x = (u.val i).val (rho a) (rho b) x := rfl

theorem retime_base (n : ℕ) (I : Type) (k : ℕ) :
    retime (base n I k) = base n I k := rfl

theorem retime_face (u : Arr n I (k+1)) (j : Fin (k+2)) :
    retime (pull j.succAbove u) = pull j.succAbove (retime u) := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a b
  change (u.val i).val (stdSimplex.map j.succAbove (rho a))
      (stdSimplex.map j.succAbove (rho b)) =
    (u.val i).val (rho (stdSimplex.map j.succAbove a)) (rho (stdSimplex.map j.succAbove b))
  rw [rho_face,rho_face]

def rt (n : ℕ) (I : Type) : (X n I).A →+ (X n I).A :=
  FreeAbelianGroup.lift (fun u : Σ k, (X n I).obj k =>
    Model.gen (M := X n I) (n := u.1) (retime u.2))

theorem rt_gen (u : Arr n I k) :
    rt n I (Model.gen (M := X n I) u) = Model.gen (M := X n I) (retime u) :=
  FreeAbelianGroup.lift_apply_of _ _

end HTFirst.A
