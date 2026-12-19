import SlitStronger

/-!
# Parallel copies and one compact step respecting extra supports
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Profile
open Rapid Filter Set ThinArray.Internal Tail

variable {I P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Group G]
  {a b : Weight I} {w : Witness a} {A : Profile I P} {T : Track a b ℝ}
  {s t : I → Finset ℕ}

lemma zone_grow (A : Profile I P) {R S : ℝ} (hr : 0 ≤ R) (hs : R ≤ S) (u : ℝ) (i : I) :
    A.zone u R i ⊆ A.zone u S i :=
  fun _ h => ⟨box_le le_rfl hr hs h.1,A.grow le_rfl hr hs h.2⟩

lemma cap (f : G →* A.piece w) (l : List G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ l, ∀ᶠ i in cofinite,
      Fixes (A.zone (w.val i) R i) (row (f x).val i) := by
  choose r hr he using fun x => Held.support (A:=A) (f x).property (row_over (f x).val)
  obtain ⟨S,hS⟩ := (l.finite_toSet.image r).exists_le
  exact ⟨max 0 S,le_max_left ..,fun x hx => (he x).mono fun _ hi => fixes_le hi
    (A.zone_grow (hr x) ((hS _ ⟨x,hx,rfl⟩).trans (le_max_right ..)) _ _)⟩

variable [FiniteDimensional ℝ P]

lemma copies_mem (hs : T.Valid s) (x : A.group b) :
    T.copies hs x.val ∈ A.piece T.collar := by
  obtain ⟨v,hv⟩ := x.property
  obtain ⟨R,hr,hR⟩ := hv.relax (v.faster.trans T.fast).eventually_le
  have h := T.copies_apply hs (agent x.val)
  rw [agent_eq] at h
  refine ⟨R,hr,?_⟩
  filter_upwards [hR,h] with i hi hj
  intro z hz
  have he : T.wave i (s i) ((agent x.val).val i) z = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply sub_eq_zero.mpr
    apply hi
    change z.2 - 0 ∉ _
    rwa [sub_zero]
  rw [hj,Track.paste,he,add_zero]

def copies (A : Profile I P) (T : Track a b ℝ) (hs : T.Valid s) :
    A.group b →* A.piece T.collar :=
  ((T.copies hs).comp (A.group b).subtype).codRestrict _ (copies_mem hs)

theorem step (hA : A.Realized) {f g : G →* A.piece w} {φ : I → Equiv.Perm (ℝ × P)}
    (h : Fast w φ) (e : ∀ x, ∀ᶠ i in cofinite,
      φ i * (row (f x).val i).val * (φ i)⁻¹ = (row (g x).val i).val) (l : List G) :
    ∃ m : A.piece w, ∀ x ∈ l, m * f x * m⁻¹ = g x := by
  obtain ⟨R,hr,hR⟩ := cap f l
  obtain ⟨U,hU,hzone⟩ := hA a
  obtain ⟨y,hy,⟨S,hs,hS⟩,hg⟩ := hU.localize h hr
  have hf : (thinRegion a ℝ P).Fits w y := by
    refine ⟨S,hs,?_⟩
    filter_upwards [hS] with i hi
    exact fun z hz => hi z (by rw [hzone];exact fun he => hz he.1)
  obtain ⟨v,hv,hv'⟩ := compact_representative hy hf
  have hm : atRate hv ∈ A.piece w := by
    refine ⟨S,hs,?_⟩
    filter_upwards [row_at hv,hv',hS] with i hi hj hk
    intro z hz
    rw [hi]
    change (underlying I _ v i) z = _
    rw [hj]
    exact hk z (by rw [hzone];exact fun he => hz he.2)
  refine ⟨⟨_,hm⟩,?_⟩
  intro x hx
  apply Subtype.ext
  apply Subtype.ext
  change germ v * (f x).val.val * (germ v)⁻¹ = (g x).val.val
  rw [← row_eq (f x).val,← row_eq (g x).val,← map_inv,← map_mul,← map_mul,germ_eq]
  filter_upwards [hv',hg,e x,hR x hx] with i hi hj hk hl
  apply Subtype.ext
  have h₀ (z) (hz : z ∈ A.zone (w.val i) R i) : φ i z = (v i).val z := by
    rw [← hj.1 _ (by rwa [hzone]),← hi]
    rfl
  exact (Region.agree_conj h₀ (z:=(row (f x).val i).val) hl).trans hk

theorem move_block (hA : A.Realized) (hs : T.Valid s) (ht : T.Valid t)
    (he : ∀ i, t i = (s i).image Nat.succ) (u : List (A.group b)) :
    ∃ m : A.piece T.collar, ∀ x ∈ u,
      m * A.copies T hs x * m⁻¹ = A.copies T ht x := by
  apply step hA (T.step_fast P) _ u
  intro x
  have h₁ := T.copies_apply hs (agent x.val)
  have h₂ := T.copies_apply ht (agent x.val)
  rw [agent_eq] at h₁ h₂
  filter_upwards [h₁,h₂] with i hi hj
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.ext
  intro z
  change Rapid.act (row (T.copies hs x.val) i) z + T.jump P i 1 =
    Rapid.act (row (T.copies ht x.val) i) (z + T.jump P i 1)
  rw [hi,hj,he,T.paste_step]

end HaefligerThurston.ThinArray.Slit.Profile
