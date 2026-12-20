import EvaluationResidual
/-!
# Actual ODE motion of an arbitrary supported uniform generator

Its pullback admits the formal operator expansion modulo time^(D*n) in
the uniform ring itself. The quotient is explicitly constructed and proved
to have a fixed loss for all subsequent differentiations.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

lemma region_le {s t : ℝ} (h : s ≤ t) :
    region ι J s ≤ region ι J t := by
  intro f hf p x hx
  exact hf p x ((add_le_add_right (mul_le_mul_of_nonneg_right h p.β.property.1.le) _).trans_lt hx)

lemma input_inside (ι : Type) [Fintype ι] [DecidableEq ι] (j : J) :
    input ι j ∈ region ι J 0 := by
  intro p x hx
  exact p.inside j x (by simpa using hx)

structure Motion (ι J : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) where
  pos : 0 < D
  X : ι → R ι J
  inside : ∀ i, X i ∈ region ι J 1
  path : ∀ p : Data ι J, Flow (p.t.val^D) ((atData p).hom ∘ X)

namespace Motion
variable (Φ : Motion ι J D)

lemma supported (p : Data ι J) : ((atData p).hom ∘ Φ.X) ∈ onBall ι 2 :=
  fun i => supported_box le_rfl (Φ.inside i) p

def raw (f : R ι J) : Fam ι J := fun p => (Φ.path p).pull (f.val p) 1

def poly (f : R ι J) (n : ℕ) : R ι J :=
  taylor (chart ι J) ((time ι J)^D) n Φ.X f

lemma poly_at (f : R ι J) (n : ℕ) (p : Data ι J) :
    (Φ.poly f n).val p =
      taylor (Smooth.chart ι) (K ι (p.t.val^D)) n ((atData p).hom ∘ Φ.X) (f.val p) := by
  change (atData p).hom (taylor _ _ _ _ _) = _
  rw [(atData p).taylor_map, map_pow, ←K_pow]
  rfl

def quotient (f : R ι J) (n : ℕ) : Fam ι J := fun p =>
  K ι ((p.t.val^D)^n)⁻¹ * (Φ.raw f p - (Φ.poly f n).val p)

theorem tame_quotient (f : R ι J) (n : ℕ) : Tame (Φ.quotient f n) := by
  obtain ⟨a,c,hc,hX⟩ := Uniform.common Φ.X
  obtain ⟨b,hb,hcb,hs⟩ := Uniform.small hc hX le_rfl Φ.inside
  obtain ⟨e,u,hu,hf⟩ := (show Tame f.val from f.property)
  refine ⟨a+e+n+1,_,hb.add hu,?_⟩
  intro r m A hA
  obtain ⟨W,hW,q⟩ := Uniform.bounds hX (r+n) (m+n+1) hA
  obtain ⟨V,hV,q'⟩ := hf (r+n) (m+n) A hA
  refine ⟨_, Cheap.flow ι hW (Cheap.op ι hW hV r n) r, ?_⟩
  intro p H h x hx
  have h₀ := zero_le_one.trans h.large
  have kb (w) : b w ≤ b w + u w := le_add_of_nonneg_right (hu.nn _)
  have kt (w) : u w ≤ b w + u w := le_add_of_nonneg_left (hb.nn _)
  have ht := hs p (h.scale.weaken kb) (h.low.down (by omega))
  have hz : |p.t.val^D| ≤ |p.t.val| := by
    rw [abs_of_pos (pow_pos p.t.property.1 _), abs_of_pos p.t.property.1]
    simpa using pow_le_pow_of_le_one p.t.property.1.le p.t.property.2 (show 1 ≤ D from Φ.pos)
  have hi (i : ι) : All H (r+n) (m+n+1) (W p.β) ((atData p).hom (Φ.X i)) :=
    (q i p H (h.weaken (by omega) (fun w => (hcb w).trans (kb w)) (by omega) (by omega))).all
      h₀ (hW.nn _) (supported_box le_rfl (Φ.inside i) p)
  have hv := q' p H (h.weaken (by omega) kt (by omega) (by omega))
  have he := (Φ.path p).local_remainder (n:=n) (r:=r) (m:=m) (ht.restrict hz)
    (Φ.supported p) h.large (hW.nn _) hi hv x hx
  rw [abs_of_pos (pow_pos p.t.property.1 D)] at he
  rw [quotient, poly_at]
  exact At.divide (pow_pos (pow_pos p.t.property.1 D) n) he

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

end Motion
end HaefligerThurston.Evaluation
