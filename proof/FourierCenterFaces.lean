import FourierCenterHull
/-!
# Changing reference after a base face and reading the resulting shuffle

Only one doubling is required for any change of base vertex within
the same admissible base set. When the output is returned to the
upper group the bound is linear in the current central allowance.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N k j : ℕ}
  {t h R B : ℝ} {S : Set (Space ι)}
  (b : UpperBlock ι H n) {A : Set (High ι H n)} {U : Set (Low ι H n)}
  {V : Set b.space} {a c : Low ι H n}

theorem rebase_write (hb : b.Valid j) (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (hB : 0≤B) (e : sectionCost n R ≤ B) (q : Vertex N t h R S a c)
    (u : (b.test (probes ι H (n+1) N h S ht.le hB)).cloud.good k V) :
    ∃ W, (b.test (probes ι H (n+1) N h S ht.le hB)).cloud.good (k+1) W ∧
      ∀ z ∈ V, z*(coords b t).ref a*(coords b t).anti c ∈ W := by
  let D := (fun z => z*(coords b t).ref a*(coords b t).anti c) '' V
  have hd : ∀ z ∈ D, ∀ w ∈ D, NearTop b N t h (amount B (k+1)) S z w := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    dsimp only
    rw [mul_assoc,mul_assoc]
    exact translated_step b ht hr hh hn e (read b hb ht hB u z hz w hw) q
  obtain ⟨W,hW,hw⟩ := write b hb ht hB hd
  exact ⟨_,hW,fun z hz => hw ⟨z,hz,rfl⟩⟩

theorem rebase_cut (hb : b.Valid j) (ht : 0<t) (hu : t≤1)
    (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (u : Grouped N t h R S A) (ha : a ∈ baseOf b t A) (hc : c ∈ baseOf b t A)
    (p : (b.test (probes ι H (n+1) N h S ht.le
      (hr.trans (center_ge ι H n hr)))).cloud.good k V) :
    ∃ W, (b.test (probes ι H (n+1) N h S ht.le
      (hr.trans (center_ge ι H n hr)))).cloud.good (k+1) W ∧
      ∀ z ∈ V, z*(coords b t).ref a*(coords b t).anti c ∈ W :=
  rebase_write b hb ht (hr.trans (base_ge _ _ _ hr)) hh hn
    (hr.trans (center_ge _ _ _ hr)) (center_ge_section _ _ _ hr)
    (grouped_base ht.le hu hr u a ha c hc) p

def output (t : ℝ) (V : Set b.space) (a : Low ι H n) (U : Set (Low ι H n)) :=
  (coords b t).split.symm '' (((fun z => z*(coords b t).ref a) '' V) ×ˢ U)

lemma includes {z : b.space} (hz : z ∈ V) (hc : c ∈ U) :
    (coords b t).split.symm (z*(coords b t).ref a,c) ∈ output b t V a U :=
  ⟨_,⟨⟨z,hz,rfl⟩,hc⟩,rfl⟩

theorem restore_read (hb : b.Valid j) (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (hB : 0≤B) (u : Grouped N t h R S U) (ha : a ∈ U)
    (p : (b.test (probes ι H (n+1) N h S ht.le hB)).cloud.good k V) :
    Grouped N t h (restoredCost ι H n (amount B k) R) S (output b t V a U) := by
  rintro _ ⟨⟨z,c⟩,⟨⟨v,hv,he⟩,hc⟩,rfl⟩ _ ⟨⟨w,d⟩,⟨⟨l,hl,hf⟩,hd⟩,rfl⟩
  change _ = z at he
  change _ = w at hf
  subst z;subst w
  exact restore_pair b ht hr (amount_nn hB k) hh hn
    (read b hb ht hB p v hv l hl) (u a ha c hc) (u a ha d hd)

theorem restore_cut (hb : b.Valid j) (ht : 0<t) (hu : t≤1)
    (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (u : Grouped N t h R S A) (ha : a ∈ baseOf b t A)
    (p : (b.test (probes ι H (n+1) N h S ht.le
      (hr.trans (center_ge ι H n hr)))).cloud.good k V) :
    Grouped N t h (restoredCost ι H n (amount (centerCost ι H n R) k) (baseCost ι H n R))
      S (output b t V a (baseOf b t A)) :=
  restore_read b hb ht (hr.trans (base_ge _ _ _ hr)) hh hn (hr.trans (center_ge _ _ _ hr))
    (grouped_base ht.le hu hr u) ha p

theorem action_read (hb : b.Valid j) (ht : 0<t) (hB : 0≤B)
    (u : Grouped N t h R S A)
    (p : (b.test (probes ι H (n+1) N h S ht.le hB)).cloud.good k V) :
    Grouped N t h (loss ι (Stage.topRadius H (n+1))*amount B k+R) S
      ((fun z : b.space × High ι H n => (coords b t).inject z.1*z.2) '' (V ×ˢ A)) := by
  rintro _ ⟨⟨z,x⟩,⟨hz,hx⟩,rfl⟩ _ ⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩
  exact central_sum b (read_vertex b hb ht hB p z hz w hw) (u x hx y hy)

end HaefligerThurston.Fourier.Center
