import Tail

/-!
# Coordinates and conjugation for a short exact sequence
The order g = s(q) i(a) and normalization on the right are significant.
The equivalence K × Q ≃ E is only a bijection.
-/

namespace HaefligerThurston.Tail

noncomputable section

variable {E K Q E' Q' : Type} [Group E] [Group K] [Group Q] [Group E'] [Group Q']

namespace Chart

variable (C : Chart E K Q)

@[simp] theorem pi (a : K) : C.p (C.i a) = 1 := (C.exactness _).mpr ⟨a,rfl⟩

def glue (v : K × Q) : E := C.s v.2 * C.i v.1

@[simp] theorem p_glue (v : K × Q) : C.p (C.glue v) = v.2 := by
  rw [glue,map_mul,pi,C.ps,mul_one]

@[simp] theorem glue_one : C.glue 1 = 1 := by simp [glue,C.s_one]

@[simp] theorem glue_fiber (a : K) : C.glue (a,1) = C.i a := by simp [glue,C.s_one]

lemma glue_bijective : Function.Bijective C.glue := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    have h : x = y := by simpa only [p_glue] using congrArg C.p e
    subst y
    have e' : C.s x * C.i a = C.s x * C.i b := e
    exact Prod.ext (C.inj (mul_left_cancel e')) rfl
  · intro g
    have h : C.p ((C.s (C.p g))⁻¹ * g) = 1 := by
      rw [map_mul,map_inv,C.ps,inv_mul_cancel]
    obtain ⟨a,ha⟩ := (C.exactness _).mp h
    refine ⟨(a,C.p g),?_⟩
    change C.s (C.p g) * C.i a = g
    rw [ha,mul_inv_cancel_left]

def coords : E ≃ K × Q := (Equiv.ofBijective C.glue C.glue_bijective).symm

@[simp] theorem coords_glue (v : K × Q) : C.coords (C.glue v) = v := C.coords.apply_symm_apply v

@[simp] theorem glue_coords (g : E) : C.glue (C.coords g) = g := C.coords.symm_apply_apply g

@[simp] theorem coords_one : C.coords 1 = 1 := by
  simpa only [glue_one] using C.coords_glue 1

@[simp] theorem snd_coords (g : E) : (C.coords g).2 = C.p g := by
  rw [← C.p_glue (C.coords g),glue_coords]

@[simp] theorem coords_i (a : K) : C.coords (C.i a) = (a,1) := by
  simpa only [glue_fiber] using C.coords_glue (a,1)

/-- The corrected last face at a vertex v, when w is the new last vertex. -/
def twistedAt (w v : K × Q) : K × Q := C.coords (C.glue v * (C.glue w)⁻¹)

@[simp] theorem twisted_base (w v : K × Q) : (C.twistedAt w v).2 = v.2 * w.2⁻¹ := by
  rw [twistedAt,snd_coords,map_mul,map_inv,p_glue,p_glue]

/-- No twisting over a constant final base edge. -/
theorem twisted_fiber {w : K × Q} (hw : w.2 = 1) (v : K × Q) :
    C.twistedAt w v = v * w⁻¹ := by
  have e : C.glue v * (C.glue w)⁻¹ = C.glue (v * w⁻¹) := by
    simp [glue,hw,C.s_one,mul_assoc]
  rw [twistedAt,e,coords_glue]

lemma conjugate_mem (g : E) (a : K) : ∃ b, C.i b = g * C.i a * g⁻¹ := by
  apply (C.exactness _).mp
  rw [map_mul,map_mul,map_inv,pi,mul_one,mul_inv_cancel]

/-- Conjugation on the kernel by any element of the middle group. -/
def act (g : E) : K →* K where
  toFun a := Classical.choose (C.conjugate_mem g a)
  map_one' := by
    apply C.inj
    rw [Classical.choose_spec (C.conjugate_mem g 1),map_one,mul_one,mul_inv_cancel]
  map_mul' a b := by
    apply C.inj
    rw [Classical.choose_spec (C.conjugate_mem g _),map_mul,map_mul,
      Classical.choose_spec (C.conjugate_mem g a),Classical.choose_spec (C.conjugate_mem g b)]
    group

@[simp] theorem i_act (g : E) (a : K) : C.i (C.act g a) = g * C.i a * g⁻¹ :=
  Classical.choose_spec (C.conjugate_mem g a)

@[simp] theorem act_one (a : K) : C.act 1 a = a := by
  apply C.inj
  simp

theorem act_mul (g h : E) (a : K) : C.act (g*h) a = C.act g (C.act h a) := by
  apply C.inj
  simp only [i_act]
  group

theorem act_inner (k a : K) : C.act (C.i k) a = k * a * k⁻¹ := by
  apply C.inj
  rw [i_act,map_mul,map_mul,map_inv]

def actEquiv (g : E) : K ≃* K where
  __ := C.act g
  invFun := C.act g⁻¹
  left_inv a := by change C.act g⁻¹ (C.act g a) = a; rw [← act_mul,inv_mul_cancel,act_one]
  right_inv a := by change C.act g (C.act g⁻¹ a) = a; rw [← act_mul,mul_inv_cancel,act_one]

/-- A horizontal edge last in a fiber/base shuffle. This is conjugation
by the lift, with no inverse on the left. -/
theorem twisted_edge (a : K) (x : Q) :
    C.twistedAt (1,x) (a,x) = (C.act (C.s x) a,1) := by
  have e : C.glue (a,x) * (C.glue (1,x))⁻¹ = C.i (C.act (C.s x) a) := by
    simp [glue]
  rw [twistedAt,e,coords_i]

/-- A square of extensions which fixes the kernel and respects sections. -/
structure Square (C : Chart E K Q) (D : Chart E' K Q') where
  top : E →* E'
  base : Q →* Q'
  on_i : ∀ a, top (C.i a) = D.i a
  on_s : ∀ x, top (C.s x) = D.s (base x)

namespace Square

variable {C : Chart E K Q} {D : Chart E' K Q'} (F : Square C D)

def prodMap : K × Q →* K × Q' := (MonoidHom.id K).prodMap F.base

@[simp] theorem prodMap_apply (v : K × Q) : F.prodMap v = (v.1,F.base v.2) := rfl

theorem on_glue (v : K × Q) : F.top (C.glue v) = D.glue (F.prodMap v) := by
  rw [glue,map_mul,F.on_i,F.on_s]
  rfl

theorem on_coords (g : E) : F.prodMap (C.coords g) = D.coords (F.top g) := by
  apply D.glue_bijective.injective
  rw [glue_coords,← F.on_glue,glue_coords]

theorem square (g : E) : F.base (C.p g) = D.p (F.top g) := by
  simpa only [prodMap_apply,snd_coords] using congrArg Prod.snd (F.on_coords g)

theorem on_twisted (w v : K × Q) :
    F.prodMap (C.twistedAt w v) = D.twistedAt (F.prodMap w) (F.prodMap v) := by
  rw [twistedAt,F.on_coords,map_mul,map_inv,F.on_glue,F.on_glue]
  rfl

theorem on_act (g : E) (a : K) : D.act (F.top g) a = C.act g a := by
  apply D.inj
  rw [i_act,← F.on_i (C.act g a),i_act,map_mul,map_mul,map_inv,F.on_i]

end Square
end Chart

namespace LeftSection

variable {p : E →* Q} {O : Subgroup E} (S : LeftSection p O)
  (H : Subgroup E) [H.Normal] [(H.map p).Normal]

/-- This realizes the map to each selected sheet, using one common section. -/
def sheet (h : H ≤ O) : Chart.Square S.chart (S.lower H h) where
  top := QuotientGroup.mk' H
  base := QuotientGroup.mk' (H.map p)
  on_i _ := rfl
  on_s _ := rfl

end LeftSection

end

end HaefligerThurston.Tail
