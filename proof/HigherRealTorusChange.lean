import HigherRealTorusTaylor

/-! Pullback of a periodic function by tame coordinates. Only the
test function needs global bounds in the difference estimate. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def change (Y : Vec ι J) (p : Data ι J) : Map ι :=
  ⟨_, vector_smooth ((atData p).hom ∘ Y)⟩

lemma change_coord (Y : Vec ι J) (p : Data ι J) (i : ι) :
    (change Y p).coord i = (Y i).val p := by
  apply Subtype.ext; funext x
  exact vector_value ((atData p).hom ∘ Y) x i

lemma change_jac {r m : ℕ} {Y : Vec ι J} {p : Data ι J} {x : Space ι} {H B : ℝ}
    (h : ∀ i, At H (r+1) (m+1) B ((Y i).val p) x) : (change Y p).Jac H r m B x := by
  intro i j
  rw [change_coord]
  exact (h j).deriv i

def applyRaw (Y : Vec ι J) (f : R ι J) : Family ι J :=
  fun p => (change Y p).pull (f.val p)

lemma tame_apply (Y : Vec ι J) {f : R ι J} (hf : IsPer f) : Tame (applyRaw Y f) := by
  let W : Option ι → R ι J := fun i => Option.elim i f Y
  obtain ⟨a,c,hc,q⟩ := common (F:=fun i => (W i).val) (fun _ => tame _)
  refine ⟨a+1,c,hc,?_⟩
  intro r m A hA B
  obtain ⟨b,hb,h⟩ := common_bounds q (r+1) (m+1) hA B
  obtain ⟨d,_,g⟩ := (q none).global hf (r+1) (m+1) hA
  refine ⟨max (d * Map.cost ι b r) 0,le_max_right _ _,?_⟩
  intro p H ht x hx
  have u := ht.weaken (a:=a) (l:=r+1) (q:=m+1) (by omega) le_rfl (by omega) (by omega)
  have v : (change Y p).Jac H r m b x := change_jac (fun i => h (some i) p H u x hx)
  apply At.enlarge _ (zero_le_one.trans ht.large) (le_max_left _ _)
  exact Map.compose ht.large hb (((g p H u _).down (by omega)).spend ht.large (by omega))
    (v.weaken ht.large (by omega) (by omega))

def applyMap (Y : Vec ι J) (f : R ι J) (hf : IsPer f) : R ι J :=
  ⟨_,tame_apply Y hf⟩

lemma at_time_mul (w : R ι J) (p : Data ι J) (n : ℕ) :
    ((time ι J ^ n) * w).val p = K ι (p.t.val^n) * w.val p := by
  change (atData p).hom (time ι J ^ n * w) = _
  rw [map_mul, map_pow, ←K_pow]
  rfl

set_option maxHeartbeats 900000 in
theorem apply_close {X Y : Vec ι J} (hxy : Close (time ι J) n X Y)
    {f : R ι J} (hf : IsPer f) :
    Cong (time ι J) n (applyMap X f hf) (applyMap Y f hf) := by
  choose V hV using (show ∀ i, ∃ w, X i - Y i = time ι J ^ n * w from hxy)
  let E : Option (ι ⊕ (ι ⊕ ι)) → R ι J :=
    fun i => Option.elim i f (Sum.elim X (Sum.elim Y V))
  obtain ⟨a,c,hc,q⟩ := common (F:=fun i => (E i).val) (fun _ => tame _)
  let quot := fun p : Data ι J => K ι (p.t.val^n)⁻¹ * (applyRaw X f p - applyRaw Y f p)
  have hq : Tame quot := by
    refine ⟨a+1,c,hc,?_⟩
    intro r m A hA B
    obtain ⟨b,hb,h⟩ := common_bounds q (r+1) (m+1) hA B
    obtain ⟨d,hd₀,g⟩ := (q none).global hf (r+1) (m+1) hA
    refine ⟨max (b*d*Map.deltaCost ι b r) 0,le_max_right _ _,?_⟩
    intro p H ht x hx
    have u := ht.weaken (a:=a) (l:=r+1) (q:=m+1) (by omega) le_rfl (by omega) (by omega)
    have e i := h i p H u
    have hu : All H (r+1) (m+1) d (f.val p) := g p H u
    have hX : (change X p).Jac H r m (b) x :=
      change_jac (fun i => e (some (.inl i)) x hx)
    have hY : (change Y p).Jac H r m (b) x :=
      change_jac (fun i => e (some (.inr (.inl i))) x hx)
    have hpos := pow_pos p.t.property.1 n
    have hd (i : ι) : At H r m (p.t.val^n * b)
        ((change X p).coord i - (change Y p).coord i) x := by
      rw [change_coord, change_coord]
      change At H r m _ ((X i - Y i).val p) x
      rw [hV, at_time_mul]
      have hn : At H r m (b) ((V i).val p) x :=
        ((e (some (.inr (.inr i))) x hx).down (by omega)).spend ht.large (by omega)
      have he := hn.scale (p.t.val^n)
      rw [abs_of_pos hpos] at he
      exact he
    have hδ := Map.delta ht.large hb (mul_nonneg hpos.le hb) hd₀ hu hX hY hd
    rw [mul_assoc (p.t.val^n), mul_assoc (p.t.val^n)] at hδ
    exact (At.divide hpos hδ).enlarge (zero_le_one.trans ht.large) (le_max_left _ _)
  refine ⟨⟨quot,hq⟩,?_⟩
  apply Subtype.ext; funext p
  rw [at_time_mul]
  apply Subtype.ext; funext x
  change value x (applyRaw X f p - applyRaw Y f p) =
    value x (K ι (p.t.val^n) * quot p)
  rw [map_mul, value_K]
  unfold quot
  rw [map_mul, value_K, mul_inv_cancel_left₀ (pow_pos p.t.property.1 n).ne']

end HaefligerThurston.TorusCalc
