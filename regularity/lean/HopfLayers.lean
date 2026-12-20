import HopfBand
import HopfLeading

/-!
# Homogeneous components and leading brackets in a positive band
-/

noncomputable section
namespace HaefligerThurston.Hopf.Band
open WeightedCE WeightedCE.Grading

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {D : Grading L}
  {a N : ℤ} {ha : 0 ≤ a} {i j k : ℕ} {x y : D.Slice a N ha}

def ord (i : ℕ) (x : D.Slice a N ha) : Prop := x ∈ layer D N ha i
def hom (i : ℕ) (x : D.Slice a N ha) : Prop := Slice.incl x ∈ D.G i

lemma ord.mono (hx : ord i x) (h : j ≤ i) : ord j x := lower_mono (Int.ofNat_le.mpr h) hx
lemma ord.first (ha' : 1 ≤ a) (x : D.Slice a N ha) : ord 1 x :=
  lower_mono (by omega : (1:ℤ) ≤ a) (mem_layer x)
lemma ord.add (hx : ord i x) (hy : ord i y) : ord i (x+y) := Submodule.add_mem _ hx hy
lemma ord.sub (hx : ord i x) (hy : ord i y) : ord i (x-y) := Submodule.sub_mem _ hx hy
lemma ord.neg (hx : ord i x) : ord i (-x) := Submodule.neg_mem _ hx
lemma ord.smul (hx : ord i x) (q : ℚ) : ord i (q • x) := Submodule.smul_mem _ _ hx
lemma ord.zero (i : ℕ) : ord i (0 : D.Slice a N ha) := Submodule.zero_mem _
lemma ord.vanish (hx : ord i x) (h : N ≤ i) : x = 0 := layer_zero hx h

lemma hom.ord (hx : hom i x) : ord i x := pure_lower le_rfl hx
lemma hom.smul (hx : hom i x) (q : ℚ) : hom i (q • x) := by
  rw [hom,map_smul]
  exact Submodule.smul_mem _ _ hx

lemma ord.br (hx : ord i x) (hy : ord j y) : ord (i+j) ⁅x,y⁆ := by
  rw [ord,Nat.cast_add]
  exact bracket_mem hx hy

lemma hom.br (hx : hom i x) (hy : hom j y) : hom (i+j) ⁅x,y⁆ := by
  rw [hom,Nat.cast_add,Slice.incl_lie]
  have e := D.bracket i j _ hx _ hy
  have h : D.mask N ⁅Slice.incl x,Slice.incl y⁆ =
      if (i:ℤ)+j < N then ⁅Slice.incl x,Slice.incl y⁆ else 0 :=
    mask_pure N (⟨_,_,e⟩ : Slot D)
  rw [h]
  split
  · exact e
  · exact Submodule.zero_mem _

lemma layer_central (ha' : 1 ≤ a) (i : ℕ) :
    CentralMod (layer D N ha i) (layer D N ha (i+1 : ℕ)) := by
  intro z w hw
  exact ((ord.first ha' z).br (show ord i w from hw)).mono (by omega)

def extract (D : Grading L) (i : ℕ) : L →ₗ[ℚ] L :=
  Finsupp.lapply (i:ℤ) ∘ₗ D.coeff

lemma extracted {v : L} {t : ℤ} (hv : v ∈ D.G t) (i : ℕ) :
    extract D i v = if (i:ℤ) = t then v else 0 := by
  change D.coeff v i = _
  rw [D.single _ _ hv,Finsupp.single_apply]
  split_ifs <;> first | rfl | omega

lemma graded_extract (D : Grading L) (i : ℕ) : D.Graded (extract D i) := by
  intro t x hx
  rw [extracted hx]
  split
  · exact hx
  · exact Submodule.zero_mem _

def component (i : ℕ) : D.Slice a N ha →ₗ[ℚ] D.Slice a N ha where
  toFun x := ⟨extract D i (Slice.incl x), Submodule.mem_map.mpr
    ⟨_,(graded_extract D i).lower (Slice.lower_incl x), by
      rw [(graded_extract D i).comm _ (Slice.lower_incl x),Slice.fixed]⟩⟩
  map_add' x y := by
    apply Slice.incl_injective
    change extract D i (Slice.incl (x+y)) = extract D i (Slice.incl x) + extract D i (Slice.incl y)
    rw [map_add,map_add]
  map_smul' q x := by
    apply Slice.incl_injective
    change extract D i (Slice.incl (q • x)) = q • extract D i (Slice.incl x)
    rw [map_smul,map_smul]

lemma component_hom (hx : hom j x) (i : ℕ) :
    component i x = if i = j then x else 0 := by
  apply Slice.incl_injective
  change extract D i (Slice.incl x) = _
  simp only [extracted hx, Nat.cast_inj]
  split <;> simp

lemma hom.same (hx : hom i x) : component i x = x := by rw [component_hom hx,ite_eq_left rfl]

lemma hom_component (x : D.Slice a N ha) (i : ℕ) : hom i (component i x) := by
  have h : D.lower a ≤ (D.G i).comap (extract D i) := by
    rw [lower,Submodule.span_le]
    rintro v ⟨t,_,hv⟩
    change extract D i v ∈ D.G i
    rw [extracted hv]
    split
    · rename_i e
      rw [e]
      exact hv
    · exact Submodule.zero_mem _
  exact h (Slice.lower_incl x)

lemma ord.higher (hx : ord i x) (h : j < i) : component j x = 0 := by
  have e : D.lower i ≤ LinearMap.ker (extract D j) := by
    rw [lower,Submodule.span_le]
    rintro u ⟨t,ht,hu⟩
    change extract D j u = 0
    rw [extracted hu, ite_eq_right (by omega)]
  apply Slice.incl_injective
  rw [map_zero]
  exact e hx

lemma ord.rest (hx : ord i x) : ord (i+1) (x-component i x) := by
  have e : D.lower i ≤ (D.lower ((i:ℤ)+1)).comap (LinearMap.id - extract D i) := by
    rw [lower,Submodule.span_le]
    rintro v ⟨t,ht,hv⟩
    change v - extract D i v ∈ D.lower ((i:ℤ)+1)
    rw [extracted hv]
    split
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [sub_zero]; exact pure_lower (by omega) hv
  change Slice.incl (x - component i x) ∈ D.lower ((i+1:ℕ):ℤ)
  rw [map_sub,Nat.cast_succ]
  exact e hx

lemma hom_induction (ha' : 1 ≤ a) {P : D.Slice a N ha → Prop} (x : D.Slice a N ha)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (single : ∀ i : ℕ, 1 ≤ i → ∀ y, hom i y → P y) : P x := by
  have aux (b : ℕ) : ∀ i : ℕ, 1 ≤ i → N ≤ i+b → ∀ x : D.Slice a N ha, ord i x → P x := by
    induction b with
    | zero => intro i _ hi x hx; rw [hx.vanish (by omega)]; exact zero
    | succ b ih =>
      intro i hi h x hx
      exact (sub_add_cancel x (component i x)) ▸
        add _ _ (ih (i+1) (by omega) (by omega) _ hx.rest)
          (single i hi _ (hom_component x i))
  exact aux N.toNat 1 le_rfl (by omega) _ (ord.first ha' x)

lemma law_ord {ts : Terms} (hx : ord i x) (hy : ord j y) :
    ord (i+j) (law ts x y - (x+y)) := by
  rw [law,add_sub_cancel_left]
  exact correction_mem (stable D N ha _) (hx.br hy) _

lemma commLog_ord {ts : Terms} (ha' : 1 ≤ a) (ht : Normalized ts)
    (hx : ord i x) (hy : ord j y) :
    ord (i+j+1) (commLog ts x y - ⁅x,y⁆) :=
  commLog_leading (stable D N ha _) (layer_central ha' _) (stable D N ha _) ht (hx.br hy)

lemma component_commLog {ts : Terms} (ha' : 1 ≤ a) (ht : Normalized ts)
    (hx : ord i x) (hy : ord j y) :
    component (i+j) (commLog ts x y) = ⁅component i x,component j y⁆ := by
  have h1 := commLog_ord ha' ht hx hy
  have h2 := hx.rest.br hy
  have h3 := (hom_component x i).ord.br hy.rest
  have e := (h1.add ((h2.mono (by omega)).add (h3.mono (by omega)))).higher
    (show i+j < i+j+1 by omega)
  rw [sub_lie,lie_sub,sub_add_sub_cancel,sub_add_sub_cancel,map_sub,sub_eq_zero,
    ((hom_component x i).br (hom_component y j)).same] at e
  exact e

end HaefligerThurston.Hopf.Band
