import ThinArrayInside

/-!
# Action of the compact reserved compression on the thin tail group

A single spatial permutation need not itself converge rapidly as a
constant family. Conjugation still preserves the thin subgroup and
acts on the supports by the literal spatial map.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Set Metric Real

variable {I D Q P E : Type} [NormedAddCommGroup D] [NormedAddCommGroup Q]
  [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ Q] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {w : Witness a} {g : Diff (Space D Q P)} {r R S : ℝ}

lemma Squeeze.maps (h : Squeeze r g) (t R : ℝ) :
    MapsTo (act g) (box D (Q × P) t R) (box D (Q × P) t R) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := box_iff.mp hz
  rw [box_iff,act,h.narrow,Prod.norm_def,h.passive]
  rw [Prod.norm_def] at h₂
  exact ⟨h₁,max_le ((h.nonexp _).trans (le_of_max_le_left h₂)) (le_of_max_le_right h₂)⟩

def anchor (I : Type) (g : Diff E) := germ (fun _ : I => g.val)

lemma conjugation_raw {x : I → Equiv.Perm E} {y : ambient a E} {g : Diff E}
    (he : y.val = anchor I g * germ x * (anchor I g)⁻¹) :
    y.val = germ (fun i => g.val*x i*g.val⁻¹) := by
  rw [he,anchor,←map_inv,←map_mul,←map_mul]
  rfl

lemma Region.Held.fixed_by {U : Region a E} {x : U.mark} (h : Region.Held x w R)
    {g : Diff E} (hg : ∀ i, ∀ z ∈ U.zone w R i, g • z = z) :
    anchor I g * x.val.val * (anchor I g)⁻¹ = x.val.val := by
  obtain ⟨u,hu,e,he⟩ := h
  rw [e]
  change anchor I g * germ u * (anchor I g)⁻¹ = germ u
  rw [anchor,← map_inv,← map_mul,← map_mul,germ_eq]
  filter_upwards [he] with i hi
  have eq := Region.agree_conj (x:=(1:Equiv.Perm E)) (y:=g.val) (hg i) hi
  rw [one_mul,inv_one,mul_one] at eq
  exact eq.symm

lemma Region.Held.conjugate {U V : Region a E} {x : U.mark} (h : Region.Held x w R)
    {g : Diff E} {y : ambient a E} (hy : y.val = anchor I g * x.val.val * (anchor I g)⁻¹)
    (hs : 0 ≤ S) (hg : ∀ i, MapsTo (act g) (U.zone w R i) (V.zone w S i)) : y ∈ V.mark := by
  obtain ⟨u,hu,e,he⟩ := h
  obtain ⟨v,z,hz,rfl⟩ := ambient_out y
  rw [e] at hy
  have eq : z =ᶠ[cofinite] fun i => g.val*u i*g.val⁻¹ :=
    germ_eq.mp (conjugation_raw (x:=u) (y:=hz.classOf) hy)
  apply (Region.mem hz).mpr
  refine ⟨w,S,hs,?_⟩
  filter_upwards [he,eq] with i hi hj
  intro p hp
  have hn : g.val⁻¹ p ∉ U.zone w R i := by
    intro ha
    have hb := hg i ha
    change g.val (g.val⁻¹ p) ∈ _ at hb
    exact hp ((g.val.apply_symm_apply p) ▸ hb)
  rw [hj,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hi _ hn]
  exact g.val.apply_symm_apply _

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ P]

lemma Squeeze.conjugate_array (hg : Squeeze r g) {x : I → Diff (Space D Q P)} (h : Over w x) :
    Over w ((fun _ => g)*x*(fun _ => g)⁻¹) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨h.decay.conjugate w.nonneg isClosed_univ convex_univ
    (fun _ z hz => False.elim (hz (mem_univ z))) (Controlled.const _ _ g),R,hr,?_⟩
  intro i
  exact fixes_le ((hR i).image (g:=g)) (hg.maps _ _).image_subset

theorem Squeeze.endomorphism (hg : Squeeze r g) (a : Weight I) :
    ∃ φ : (thinRegion a D (Q × P)).mark →* (thinRegion a D (Q × P)).mark,
      ∀ u, (φ u).val.val = anchor I g * u.val.val * (anchor I g)⁻¹ := by
  let K := (thinRegion a D (Q × P)).mark
  have act_mem (u : K) : ∃ v : K, v.val.val = anchor I g * u.val.val * (anchor I g)⁻¹ := by
    obtain ⟨z,rfl⟩ := forget_surjective a D (Q × P) u
    obtain ⟨w,h⟩ := arrays_iff.mp z.property
    exact ⟨forget a ⟨_,w,hg.conjugate_array h⟩,rfl⟩
  choose φ hφ using act_mem
  refine ⟨⟨⟨φ,?_⟩,?_⟩,hφ⟩
  · apply Subtype.ext
    apply Subtype.ext
    rw [hφ]
    change anchor I g * 1 * (anchor I g)⁻¹ = 1
    group
  · intro x y
    apply Subtype.ext
    apply Subtype.ext
    change (φ (x*y)).val.val = (φ x).val.val * (φ y).val.val
    rw [hφ,hφ,hφ]
    change anchor I g * (x.val.val * y.val.val) * (anchor I g)⁻¹ = _
    group

end HaefligerThurston.ThinArray
