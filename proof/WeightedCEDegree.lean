import WeightedCE

/-! Homogeneous chains, supports, and the reduced CE complex. -/

namespace HaefligerThurston.WeightedCE

noncomputable section

open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I J : Submodule ℚ L} {p q : ℕ} {x : L} {u v : E L}

def Stable (I : Submodule ℚ L) := ∀ x : L, ∀ y ∈ I, ⁅x,y⁆ ∈ I

lemma Stable.left (h : Stable I) (hx : x ∈ I) (y : L) : ⁅x,y⁆ ∈ I := by
  rw [← lie_skew]
  exact I.neg_mem (h y x hx)

lemma stable_top : Stable (⊤ : Submodule ℚ L) := fun _ _ _ => Submodule.mem_top

def W (I : Submodule ℚ L) (p : ℕ) : Submodule ℚ (E L) := (I.map (ι ℚ)) ^ p

@[simp] lemma W_zero : W I 0 = 1 := pow_zero _
@[simp] lemma W_one : W I 1 = I.map (ι ℚ) := pow_one _
lemma W_succ : W I (p+1) = I.map (ι ℚ) * W I p := pow_succ' _ _
lemma W_top : W (⊤ : Submodule ℚ L) p = ⋀[ℚ]^p L := by
  simp [W,exteriorPower]

lemma scalar_mem (r : ℚ) : algebraMap ℚ (E L) r ∈ W I 0 := by
  rw [W_zero]; exact Submodule.algebraMap_mem _

lemma unit_mem : (1 : E L) ∈ W I 0 := by simp

lemma single_mem (hx : x ∈ I) : ι ℚ x ∈ W I 1 := by
  rw [W_one]; exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩

lemma cons_mem (hx : x ∈ I) (hu : u ∈ W I p) : ι ℚ x * u ∈ W I (p+1) := by
  rw [W_succ]; exact Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) hu

lemma join_mem (hu : u ∈ W I p) (hv : v ∈ W I q) : u*v ∈ W I (p+q) := by
  unfold W; rw [pow_add]; exact Submodule.mul_mem_mul hu hv

lemma snoc_mem (hu : u ∈ W I p) (hx : x ∈ I) : u * ι ℚ x ∈ W I (p+1) :=
  join_mem hu (single_mem hx)

@[elab_as_elim] lemma W_induction {P : ∀ (n : ℕ) (u : E L), u ∈ W I n → Prop}
    (scalar : ∀ r : ℚ, P 0 (algebraMap ℚ _ r) (scalar_mem r))
    (add : ∀ n u v (hu : u ∈ W I n) (hv : v ∈ W I n), P n u hu → P n v hv → P n (u+v) (Submodule.add_mem _ hu hv))
    (cons : ∀ n x u (hx : x ∈ I) (hu : u ∈ W I n), P n u hu → P (n+1) (ι ℚ x * u) (cons_mem hx hu))
    (hu : u ∈ W I p) : P p u hu := by
  refine Submodule.pow_induction_on_left' _ (C := P) scalar ?_ ?_ hu
  · intro u v n hu hv iu iv; exact add n u v hu hv iu iv
  · intro a ha n u hu iu
    obtain ⟨x,hx,rfl⟩ := ha
    exact cons n x u hx hu iu

@[elab_as_elim] lemma W_succ_induction {P : E L → Prop} (hu : u ∈ W I (p+1))
    (cons : ∀ x ∈ I, ∀ z ∈ W I p, P (ι ℚ x * z))
    (add : ∀ a b, P a → P b → P (a+b)) : P u := by
  rw [W_succ] at hu
  refine Submodule.mul_induction_on hu ?_ add
  rintro _ ⟨x,hx,rfl⟩ z hz
  exact cons x hx z hz

lemma W_mono (h : I ≤ J) : W I p ≤ W J p := by
  intro u hu
  induction hu using W_induction with
  | scalar r => exact scalar_mem r
  | add _ _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | cons _ _ _ hx _ ih => exact cons_mem (h hx) ih

lemma act_mem (hI : Stable I) (x : L) (hu : u ∈ W I p) : act x u ∈ W I p := by
  induction hu using W_induction with
  | scalar r => rw [act_scalar]; exact Submodule.zero_mem _
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ y _ hy hu ih =>
    rw [act_cons]
    exact Submodule.add_mem _ (cons_mem (hI x y hy) hu) (cons_mem hy ih)

lemma d_zero_mem (hu : u ∈ W I 0) : d u = 0 := by
  rw [W_zero] at hu
  obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hu
  exact d_scalar r

lemma d_one_mem (hu : u ∈ W I 1) : d u = 0 := by
  rw [W_one] at hu
  obtain ⟨x,_,rfl⟩ := hu
  exact d_single x

lemma d_mem (hI : Stable I) (hu : u ∈ W I (p+1)) : d u ∈ W I p := by
  induction p generalizing u with
  | zero => rw [d_one_mem hu]; exact Submodule.zero_mem _
  | succ p ih =>
    refine W_succ_induction hu ?_ ?_
    · intro x hx z hz
      rw [d_cons]
      exact Submodule.sub_mem _ (act_mem hI x hz) (cons_mem hx (ih hz))
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

/-- One marked slot followed by q arbitrary slots. -/
def marked (O : Submodule ℚ L) (q : ℕ) := O.map (ι ℚ) * W ⊤ q

@[simp] lemma marked_zero : marked I 0 = W I 1 := by simp [marked]

lemma mark_mem (hx : x ∈ I) (hu : u ∈ W ⊤ p) : ι ℚ x * u ∈ marked I p :=
  Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) hu

@[elab_as_elim] lemma mark_induction {P : E L → Prop} (hu : u ∈ marked I p)
    (cons : ∀ x ∈ I, ∀ z ∈ W ⊤ p, P (ι ℚ x * z))
    (add : ∀ a b, P a → P b → P (a+b)) : P u := by
  refine Submodule.mul_induction_on hu ?_ add
  rintro _ ⟨x,hx,rfl⟩ z hz
  exact cons x hx z hz

lemma swap_neg (x y : L) (z : E L) :
    ι ℚ x * (ι ℚ y * z) = -(ι ℚ y * (ι ℚ x * z)) :=
  eq_neg_of_add_eq_zero_left (swap x y z)

lemma prefix_mark (x : L) (hu : u ∈ marked I p) : ι ℚ x * u ∈ marked I (p+1) := by
  refine mark_induction hu ?_ ?_
  · intro y hy z hz
    rw [swap_neg]
    exact Submodule.neg_mem _ (mark_mem hy (cons_mem Submodule.mem_top hz))
  · intro a b ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb

lemma act_mark (hI : Stable I) (hx : x ∈ I) (hu : u ∈ W ⊤ (p+1)) :
    act x u ∈ marked I p := by
  induction p generalizing u with
  | zero =>
    rw [W_one] at hu
    obtain ⟨y,_,rfl⟩ := hu
    rw [act_single,marked_zero]
    exact single_mem (hI.left hx y)
  | succ p ih =>
    refine W_succ_induction hu ?_ ?_
    · intro y _ z hz
      rw [act_cons]
      exact Submodule.add_mem _ (mark_mem (hI.left hx y) hz) (prefix_mark y (ih hz))
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

lemma d_mark (hI : Stable I) (hu : u ∈ marked I (p+1)) : d u ∈ marked I p := by
  refine mark_induction hu ?_ ?_
  · intro y hy z hz
    rw [d_cons]
    exact Submodule.sub_mem _ (act_mark hI hy hz) (mark_mem hy (d_mem stable_top hz))
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

variable {M : Type} [LieRing M] [LieAlgebra ℚ M]

lemma map_mem {J : Submodule ℚ M} (f : L →ₗ[ℚ] M) (h : ∀ x ∈ I, f x ∈ J)
    (hu : u ∈ W I p) : ExteriorAlgebra.map f u ∈ W J p := by
  induction hu using W_induction with
  | scalar r => rw [AlgHom.commutes]; exact scalar_mem r
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ x _ hx _ ih => rw [map_mul,map_apply_ι]; exact cons_mem (h x hx) ih

end
end HaefligerThurston.WeightedCE
