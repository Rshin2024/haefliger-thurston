import TransportCore.WallSlotAppend

/-! The cost of merging two bar slots. The factor four allows
two unit subtractions, including when one or both slots are vertices. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement
namespace Cluster
variable {Q : Menu P} {C : Cluster G} {v : Bar (Label G) (Normal G)} {m : ℕ}


lemma gen_terms {i : Label G} (u : C.point Q k (simplex i.val)) :
    Terms (C.point Q k) 2 ((basis G).gen i) := by
  change Terms _ _ ((ringData G).center (simplex i.val))
  rw [DGA.center_eq]
  apply (Terms.single u).sub (m:=1)
  change Terms _ 1 (eps G (simplex i.val) • (1:Normal G))
  cases i.val with
  | nil => rw [simplex_nil,map_zero,zero_smul]; exact Terms.empty
  | cons x l =>
    cases l with
    | nil => rw [eps_point,one_zsmul];exact Terms.single (C.point_unit Q k)
    | cons y l => rw [eps_higher,zero_smul];exact Terms.empty

lemma fourfold (P : Price) (k : ℕ) : 2 * (2 * P.w k) ≤ P.w (k+2) := by
  rw [two_mul,two_mul]
  exact (Nat.add_le_add (P.plus _) (P.plus _)).trans (P.plus _)

lemma slots_mul {i j : Label G} (u : C.point Q k (simplex i.val))
    (v : C.point Q k (simplex j.val)) :
    Terms (C.point Q (k+1)) (P.w (k+2)) ((ringData G).s ((basis G).gen i)*(basis G).gen j) := by
  rw [(shape G).parity ((grading G).gen i)]
  apply Terms.enlarge _ (fourfold P k)
  apply ((gen_terms u).signed ((grading G).wt i)).map (AddMonoidHom.mulRight _)
  intro a ha
  exact (gen_terms v).map (AddMonoidHom.mulLeft a) (fun _ hb => C.point_product Q ha hb)

lemma loose_right {a : Normal G} {l : List (Label G)} (u : C.listOK Q k l)
    (h : Terms (C.point Q k) m a) : Terms (C.loose Q k) m (single l a) :=
  h.change (singleAddHom l) fun b w => ⟨l,b,u,w,rfl⟩

lemma front_terms {l : List (Label G)} {i : Label G} (u : C.point Q k (simplex i.val))
    (w : C.listOK Q k l) :
    Terms (C.loose Q (k+1)) (P.w (k+2))
      ((basis G).front ((ringData G).s ((basis G).gen i)) (single l 1)) := by
  cases l with
  | nil =>
    change Terms _ _ ((basis G).front _ (empty _ 1))
    rw [Basis.front_empty,DGA.involutive,mul_one]
    have e : 2 ≤ P.w (k+2) := (Nat.add_le_add (P.one (k+1)) (P.one (k+1))).trans (P.plus _)
    exact (loose_raise (Nat.le_succ _) (loose_right w (gen_terms u))).enlarge e
  | cons j l =>
    rw [Basis.front_cons]
    obtain ⟨v,s⟩ := list_cons.mp w
    exact put_terms (slots_mul u v)
      ⟨l,1,list_raise (Nat.le_succ _) s,C.point_unit Q _,rfl⟩

end Cluster
end FiniteOrderTools.Wall.Tuples
