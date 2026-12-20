import FourierMixRows
/-!
# The local Bridge interface for the actual Wall contraction

Rows and primitives are controlled on individual signed slots. The
algebraic maps, labels and symmetry assignment remain unchanged when
the test levels and analytic envelopes vary.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Center Center.StageData

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {z : Profile} {P : Wall.Price}
  {x : (formalResolution ι H n).index →₀ Normal (Actual ι)}

lemma hom_terms (s : Schedule ι H n) (R : Set (Actual ι)) (hl : l≤p)
    (e : s.RawItem (torus ι) R (Y s p) k l x) :
    Terms (Cluster.items (poly ⌈H.val⌉₊) (s.actualWords (torus ι) R) (Y s p)
      (k+hom ι n p) (l+1))
      (Wall.Tuples.allowance ⌈H.val⌉₊ (k+hom ι n p)) ((contraction s).H x) := by
  have v := (formalResolution ι H n).signed_h (torus ι) s R (Nat.le_ceil _)
    (Nat.lt_succ_of_le hl) (Terms.single e)
  rw [one_mul] at v
  exact v

namespace Permit
variable [Nonempty ι] (u : Permit s U z P D p)

theorem contract (i : ℕ) (hl : l≤p)
    (v : u.guard.scale.centered (assigned s z D p) (formalResolution ι H n).height i l x) :
    Terms (u.guard.scale.centered (assigned s z D p) (formalResolution ι H n).height
      (i+1) (l+1)) (P.w i) ((contraction s).H x) := by
  by_cases hi : i+1 ≤ D
  · obtain ⟨t,X,m,a,b⟩ := u.cover
    have h₀ : i≤D := by omega
    have e := start_le ι n p (z.level i) (z.len i)
    have q : feed ι n p (z.level i) (z.len i) ≤ result ι n p (z.level i) (z.len i) :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have hh := Guard.input (v:=u.guard) (B:=Y s p) h₀ u.vacant (a.mono (z.grows h₀)) b
      (u.room_at h₀) (Nat.le_add_right _ p) (s.live_mono (Nat.le_succ _) (u.live_at hi q))
      (hl.trans (Nat.le_add_left _ _)) v
    exact u.take hi (e.trans (Nat.le_add_right _ _))
      (Nat.add_le_add_right (Nat.le_add_right _ _) _) (hom_terms s _ hl hh)
  · obtain ⟨r,ht,hs,ho⟩ := switch s ∅
    have hh := Guard.inactive (v:=u.guard) hs ho hl le_rfl v
    have y := hom_terms r Set.univ hl hh
    rw [contraction,ht] at y
    exact u.inactive (B:=Y s p) (by omega) (by unfold bill;omega) y

theorem local_control (u : Permit s U z P D p) :
    Scale.Local (contraction s) u.guard.scale (assigned s z D p) p where
  root i _ := (formalResolution ι H n).base_ok s (p+1) (z.level i)
  rows := u.rows
  contract i _ hl _ := u.contract i hl

end Permit
end HaefligerThurston.Fourier.Tower.Mix
