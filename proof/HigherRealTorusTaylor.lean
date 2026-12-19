import HigherRealTorusRemainder

/-! The negative flow acts on the periodic-input calculus, with a
genuine uniform Taylor quotient at every spatial order. -/

noncomputable section
namespace HaefligerThurston.TorusCalc.Motion
open Smooth Evaluation
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} (Φ : TorusCalc.Motion ι J D)

def raw (f : R ι J) : Family ι J := fun p => (Φ.path p).pull (f.val p) 1

def poly (f : R ι J) (n : ℕ) : R ι J :=
  taylor (chart ι J) ((time ι J)^D) n Φ.X f

lemma poly_at (f : R ι J) (n : ℕ) (p : Data ι J) :
    (Φ.poly f n).val p =
      taylor (Smooth.chart ι) (K ι (p.t.val^D)) n ((atData p).hom ∘ Φ.X) (f.val p) := by
  change (atData p).hom (taylor _ _ _ _ _) = _
  rw [(atData p).taylor_map, map_pow, ←K_pow]
  rfl

def quotient (f : R ι J) (n : ℕ) : Family ι J := fun p =>
  K ι ((p.t.val^D)^n)⁻¹ * (Φ.raw f p - (Φ.poly f n).val p)

theorem tame_quotient (f : R ι J) (n : ℕ) : Tame (Φ.quotient f n) := by
  obtain ⟨a,c,hc,hX⟩ := common (F:=fun i => (Φ.X i).val) (fun i => tame _)
  obtain ⟨b,hb,hbc,hs⟩ := small hc hX Φ.per
  obtain ⟨e,u,hu,hf⟩ := tame f
  refine ⟨a+e+n+1,min b u,lt_min hb hu,?_⟩
  intro r m A hA B
  obtain ⟨W,hW,q⟩ := global_bounds hX Φ.per (r+n) (m+n+1) hA
  obtain ⟨V,_,q'⟩ := hf (r+n) (m+n) A hA (B + Fintype.card ι * W)
  let C := flowCost ι r W (opCost ι W V r n)
  refine ⟨max C 0,le_max_right _ _, ?_⟩
  intro p H h x hx
  have kb : min b u ≤ c := (min_le_left _ _).trans hbc
  have ht := hs p (h.time.trans (min_le_left _ _)) (h.low.down (by omega))
  have hz : |p.t.val^D| ≤ |p.t.val| := by
    rw [abs_of_pos (pow_pos p.t.property.1 _), abs_of_pos p.t.property.1]
    simpa using pow_le_pow_of_le_one p.t.property.1.le p.t.property.2 (show 1 ≤ D from Φ.pos)
  have hi (i : ι) : All H (r+n) (m+n+1) W ((atData p).hom (Φ.X i)) :=
    q i p H (h.weaken (by omega) kb (by omega) (by omega))
  have hv := q' p H (h.weaken (by omega) (min_le_right _ _) (by omega) (by omega))
  have he := bounded_remainder (n:=n) (r:=r) (m:=m) (Φ.path p) (ht.restrict hz)
    h.large hW hi hv x hx
  rw [abs_of_pos (pow_pos p.t.property.1 D)] at he
  rw [quotient,poly_at]
  exact (At.divide (pow_pos (pow_pos p.t.property.1 D) n) he).enlarge
    (zero_le_one.trans h.large) (le_max_left _ _)

theorem remainder_eq (f : R ι J) (n : ℕ) :
    Φ.raw f - (Φ.poly f n).val = ((time ι J)^D).val^n * Φ.quotient f n := by
  funext p; apply Subtype.ext;funext x
  change value x (Φ.raw f p - (Φ.poly f n).val p) =
    value x (((K ι p.t.val)^D)^n * Φ.quotient f n p)
  rw [quotient, map_mul, map_mul, map_pow, map_pow, value_K, value_K,
    mul_inv_cancel_left₀ (pow_pos (pow_pos p.t.property.1 D) n).ne']

def pull (f : R ι J) : R ι J :=
  ⟨Φ.raw f, by
    have e := Φ.remainder_eq f 0
    rw [pow_zero, one_mul] at e
    rw [show Φ.raw f = Φ.quotient f 0 + (Φ.poly f 0).val from sub_eq_iff_eq_add.mp e]
    exact (Φ.tame_quotient f 0).add (Φ.poly f 0).property⟩

theorem expansion (n : ℕ) (f : R ι J) :
    Cong (time ι J ^ D) n (Φ.pull f) (taylor (chart ι J) (time ι J ^ D) n Φ.X f) := by
  refine ⟨⟨_, Φ.tame_quotient f n⟩, ?_⟩
  apply Subtype.ext
  change Φ.raw f - (Φ.poly f n).val = (((time ι J)^D)^n).val * Φ.quotient f n
  rw [Φ.remainder_eq]
  simp


def hom : R ι J →+* R ι J where
  toFun := Φ.pull
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

def coords : Vec ι J := Φ.hom ∘ (chart ι J).coord

lemma pull_time : Φ.hom (time ι J) = time ι J := rfl

lemma preserves {n : ℕ} {x y : R ι J} (h : Cong (time ι J ^ D) n x y) :
    Cong (time ι J ^ D) n (Φ.hom x) (Φ.hom y) := by
  have e := h.map (B:=R ι J) Φ.hom
  rwa [RingHom.map_pow, pull_time] at e

end HaefligerThurston.TorusCalc.Motion
