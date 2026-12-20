import FiniteDirect.SumDelta

/-!
# The finite block replacement and the initial row

The same endpoint formula treats both computations. In particular the initial
row's value is computed without choosing lifts on an infinite set of slots.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F : Type} [Group G] [Group E] [Group F]

namespace Packing
variable {C : Central E G} (B : Packing C F)
variable {w v : Table F} {s : Start} {d : ℕ}

/-- The exact ratio of the charges is the ratio of the ordered, collocated
commutator words. The hypothesis places no restriction on this central ratio. -/
theorem Z_compare (hw : B.Good w) (hv : B.Good v) (ha : SameOff (Band s d) w.a v.a)
    (hb : SameOff (Band s d) w.b v.b) (hu : SameOff (Band s d) w.u v.u) :
    B.Z v = B.Z w * delta (B.cc w s) (B.cc v s) d := by
  have hk := B.endpoint_kernel hw hv ha hb hu
  have he := B.compare_piece hw hv hu
  rw [C.fixes_pow B.Tfix d _ hk] at he
  have hout : B.piece v (away (Band s d)) = B.piece w (away (Band s d)) := by
    rw [piece,piece,same_mask ha,same_mask hb]
  have hc : Commute (changeStair B.T (B.cc w s) (B.cc v s) d)
      (B.piece w (away (Band s d))) :=
    B.separated (B.cut (B.diff_mem hw hv) _) (B.cut hw.c _)
      (mask_apart (m := Band s d) (n := away (Band s d)) (fun _ _ h e => e h) _ _)
      (B.p_change hw hv hu d) (B.p_piece hw _)
  apply C.charge_move B.Tfix (B.Z_kernel hw) (B.change_U hw hv hu)
  rw [B.whole_split hv (Band s d), B.whole_split hw (Band s d), hout,
    ← mul_assoc, he, mul_assoc _ (delta _ _ _) _, (C.central hk _).eq,
    ← mul_assoc, mul_assoc _ (changeStair _ _ _ _) _, hc.eq, ← mul_assoc]

theorem Z_replace (hw : B.Good w) (hv : B.Good v) (ha : SameOff (Band s d) w.a v.a)
    (hb : SameOff (Band s d) w.b v.b) (hu : SameOff (Band s d) w.u v.u)
    (he : run (B.cc w s) d = run (B.cc v s) d) :
    B.Z w = B.Z v := by
  rw [B.Z_compare hw hv ha hb hu,delta,he,inv_mul_cancel,mul_one]

lemma cc_blank (s : Start) : B.cc Table.blank s = fun _ => 1 := by
  funext k
  exact commutatorElement_self _

/-- The entire grid is blank outside the first d columns. Inside these
columns no independence of different rows is required. -/
theorem Z_finite (hw : B.Good w)
    (ha : ∀ i j, d ≤ j → w.a i j = 1) (hb : ∀ i j, d ≤ j → w.b i j = 1)
    (hu : ∀ i j, d ≤ j → w.u i j = 1) :
    B.Z w = run (B.cc w (fun _ => 0)) d := by
  let m := Band (fun _ => 0) d
  have le (i : Row) (j : ℕ) (e : ¬m i j) : d ≤ j := by simpa [m,Band] using e
  have h1 : SameOff m Table.blank.a w.a := fun i j e => (ha i j (le i j e)).symm
  have h2 : SameOff m Table.blank.b w.b := fun i j e => (hb i j (le i j e)).symm
  have h3 : SameOff m Table.blank.u w.u := by
    rw [Table.u_blank]
    exact fun i j e => (hu i j (le i j e)).symm
  rw [B.Z_compare B.good_blank hw h1 h2 h3, B.Z_blank,delta,B.cc_blank,run_ones,
    inv_one,one_mul,one_mul]

/-- The uncompressed initial row has fixed width and is a relator
at every retained sequence index. A single automorphism J lifts the
conjugation placing it into the first slot of the zeroth row. -/
structure Initial (w : Table F) (l : Word E) (J : MulAut E) : Prop where
  padA : ∀ ν j, l.length ≤ j → w.a (ν,0) j = 1
  padB : ∀ ν j, l.length ≤ j → w.b (ν,0) j = 1
  closes : ∀ ν, run (w.c (ν,0)) l.length = 1
  imageA : ∀ k < l.length, C.p (J (entry l k).1) =
    B.P (pick (fun _ => 0) k (w.select (fun i => i.2 = 0)).a)
  imageB : ∀ k < l.length, C.p (J (entry l k).2) =
    B.P (pick (fun _ => 0) k (w.select (fun i => i.2 = 0)).b)

namespace Initial
variable {B} {l : Word E} {J : MulAut E}

lemma closes_after (h : B.Initial w l J) (ν j : ℕ) (hj : l.length ≤ j) :
    w.u (ν,0) j = 1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show l.length ≤ j+1 by omega)
  have he : (fun t => w.c (ν,0) (l.length + t)) = fun _ => 1 := by
    funext t
    rw [Table.c,comm_apply,h.padA _ _ (by omega),commutatorElement_one_left]
  rw [Table.u,hk,run_add,h.closes,he,run_ones,one_mul]

lemma charge (h : B.Initial w l J) (hw : B.Good w) :
    B.Z (w.select (fun i => i.2 = 0)) = J (val l) := by
  have pad {x : Grid F} (a : ∀ ν j, l.length ≤ j → x (ν,0) j = 1) :
      ∀ i j, l.length ≤ j → mask (rows (fun i => i.2 = 0)) x i j = 1 := by
    rintro ⟨ν,r⟩ j hj
    cases r <;> simp [mask,rows,a _ _ hj]
  have hu : ∀ i j, l.length ≤ j → (w.select (fun i => i.2 = 0)).u i j = 1 := by
    rw [Table.u_select]
    exact pad h.closes_after
  rw [B.Z_finite (hw.select _) (pad h.padA) (pad h.padB) hu,val_run]
  change _ = J.toMonoidHom (run _ _)
  rw [map_run]
  apply run_congr
  intro k hk
  rw [map_commutatorElement]
  exact C.bracket_eq (h.imageA k hk) (h.imageB k hk)

theorem kills (h : B.Initial w l J) (hp : Perfect G) (hw : B.Good w)
    (ht : B.Z w = B.Z w.next) : val l = 1 := by
  apply J.injective
  rw [← h.charge hw,map_one,B.Z_cancel hp hw ht]

end Initial
end Packing
end
end FiniteOrderTools.Summation
