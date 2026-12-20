import FirstOrder.AValid

/-! # Placement of fitted arrays commutes with every face -/
noncomputable section
namespace HTFirst.A
open FiniteTransport Filter

variable {n k : ℕ} {I T : Type}

private theorem bound_of_glued {L : Place n I T} {x : Arr n (I × T) k}
    {i : I} {F : Joint n k → E n} (hF : Glued L x i F)
    (hf : ∀ z, Fit (L.P z) (x.val z)) {ε : ℝ} (he : 0 < ε)
    (hb : ∀ t, Bound (x.val (i,t)) ε) : Bound ⟨fromDisp F,hF.valid hf⟩ ε := by
  intro a b y
  let q : E n → Joint n k := fun v => ((a.val,b.val),v)
  have hq := (hasFDerivAt_const (𝕜 := ℝ) (x := y) (a.val,b.val)).prodMk (hasFDerivAt_id y)
  have dF := hF.smooth.differentiable (by simp) (q y)
  have hd := ((dF.hasFDerivAt.comp y hq).add (hasFDerivAt_id y)).fderiv
  change ‖fderiv ℝ ((F ∘ q) + id) y - ContinuousLinearMap.id ℝ (E n)‖ ≤ ε
  rw [hd,add_sub_cancel_right]
  apply ContinuousLinearMap.opNorm_le_bound _ he.le
  intro v
  exact hF.spatial ε he.le hb (q y) v

/-- Projecting a finite set of exceptional slots produces finitely many rows. -/
private theorem uniform_rows (x : Arr n (I × T) k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i : I in cofinite, ∀ t : T, Bound (x.val (i,t)) ε := by
  have h : Set.Finite {z : I × T | ¬Bound (x.val z) ε} := x.property ε he
  apply (h.image Prod.fst).subset
  intro i hi
  obtain ⟨t,ht⟩ := not_forall.mp hi
  exact ⟨(i,t),ht,rfl⟩

theorem packed_fitted (L : Place n I T) (x : Arr n (I × T) k)
    (hf : ∀ z, Fit (L.P z) (x.val z)) : Packs L x (packed L x) := by
  choose F hF using glued L x hf
  let y : I → Row n k := fun i => ⟨fromDisp (F i), (hF i).valid hf⟩
  have hd : Decays y := fun ε he =>
    (uniform_rows x ε he).mono fun i hi => bound_of_glued (hF i) hf he hi
  apply packed_spec
  exact ⟨⟨y,hd⟩,fun i => (hF i).fromDisp_on,fun i => (hF i).fromDisp_off⟩

theorem packed_on (L : Place n I T) (x : Arr n (I × T) k)
    (hf : ∀ z, Fit (L.P z) (x.val z)) (i : I) (t : T) (ha : L.active i t)
    (a b : Δ k) (y : E n) (hy : y ∈ L.ball i t) :
    ((packed L x).val i).val a b y =
      L.chart i t ((x.val (i,t)).val (rho a) (rho b) ((L.chart i t).symm y)) :=
  (packed_fitted L x hf).onBall i t ha a b y hy

theorem packed_off (L : Place n I T) (x : Arr n (I × T) k)
    (hf : ∀ z, Fit (L.P z) (x.val z)) (i : I)
    (a b : Δ k) (y : E n) (hy : ∀ t, L.active i t → y ∉ L.ball i t) :
    ((packed L x).val i).val a b y = y :=
  (packed_fitted L x hf).off i a b y hy

theorem packed_face (L : Place n I T) (x : Arr n (I × T) (k+1))
    (hf : ∀ z, Fit (L.P z) (x.val z)) (j : Fin (k+2)) :
    packed L (pull j.succAbove x) = pull j.succAbove (packed L x) := by
  refine (packed_fitted L _ (fun z => (hf z).face j)).unique ?_
  constructor
  · intro i t ht a b y hy
    have e := packed_on L x hf i t ht (stdSimplex.map j.succAbove a)
      (stdSimplex.map j.succAbove b) y hy
    rw [rho_face,rho_face] at e
    exact e
  · intro i a b y hy
    exact packed_off L x hf i (stdSimplex.map j.succAbove a)
      (stdSimplex.map j.succAbove b) y hy

end HTFirst.A
