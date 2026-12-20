import TransportCore.PathsCubeCollar

/-! Tuple counts for the collar, top cells and connecting prisms. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples Assembly.Prism
open Finsupp (single)
open scoped Classical

variable {n d M w b : ℕ} {l : List ℕ}

def Arity (k : ℕ) (l : List (Node Label)) := l.length=k

def compareW (n M : ℕ) := dropW n M + collarW (n+1) M n
def compareD (n : ℕ) := dropD n + collarD (n+1) n

lemma compare_price (a : Source n M l) :
    ListCost (Arity (n+2))
      (rate (compareW (n+1) M) (compareD (n+1)) (see (n+1)) (charge l))
      (compare id center old (n+1) (word l)) := by
  obtain ⟨b,e⟩ := a
  have h : l ≠ [] := by intro v;rw [v] at b;simp at b
  have r := (drop_price e h).sub (bridge_related e h)
  rw [ticket_add,b] at r
  rw [compare,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply]
  refine (r.constrain ?_).relax (fun _ g => g.1.trans (by rw [b]))
  intro i
  cases i with
  | none => exact .inl (by simp [charge,compareW])
  | some y =>
    by_cases u : ∃ x ∈ see (n+1) y, x ∈ l
    · exact .inl (rate_point u)
    right
    intro t ht
    rw [charge,ticket_fee]
    apply ite_eq_right
    intro v
    have s := ht.2 _ v
    rw [b] at s
    exact u s

def Fresh (v : Node Label) := ∃ z, v.2 = Sum.inr z

def capAt (t : ℤ) (c : Cell n) (v : Node Label) := c.uses v.1 ∧ v.2 = tag t
def sideAt (c : Cell n) (v : Node Label) := c.uses v.1 ∧ Fresh v

lemma draw_basic (y : Label) (c : Cell n) :
    draw (vertex y) n (baseCell c) = render n (single c (word [y])) := by
  have a := draw_plain (AddMonoidHom.id (Raw Label)) (vertex y) (baseCell c)
  change render n (plain _ _ _) = draw (vertex y) n (baseCell c) at a
  rw [← a,baseCell,plain_single]
  change render n (single c ((1:ℤ) • word [y])) = _
  rw [one_smul]

lemma scaled_cell (y : Label) (c : Cell n) (m : ℤ) :
    draw (vertex y) n (single c m) = m • render n (single c (word [y])) := by
  have w : single c m = m • baseCell c := by
    rw [baseCell,Finsupp.smul_single,zsmul_eq_mul,mul_one,Int.cast_id]
  rw [w,map_zsmul,draw_basic]

def topFactor (d : ℕ) := priceDraw d (d+1)
def sideFactor (d : ℕ) := priceDraw d (d+1) * d

lemma top_single (t : ℤ) (c : Cell n) (m : ℤ) (h : m ≠ 0 → c.dim=n) :
    ListCost (Arity (n+1))
      (m.natAbs • (topFactor n • ticket (capAt t c))) (draw (vertex (tag t)) n (single c m)) := by
  by_cases u : m=0
  · rw [u,Finsupp.single_zero,map_zero];exact Paid.empty
  rw [scaled_cell]
  apply Paid.integer
  refine raw_price (draw_price c [tag t] (d:=n+1) (by rw [h u];exact le_rfl)) _ ?_ ?_
  · intro xs b
    exact b.1.trans (by rw [h u];rfl)
  intro xs b y hy
  exact ⟨(b.2 y hy).1,List.mem_singleton.mp (b.2 y hy).2⟩

def side (t : ℤ) (n : ℕ) := (prismRaw id (flat center)).comp (draw (vertex (tag t)) n)

lemma side_single (t : ℤ) (c : Cell n) (m : ℤ) (h : m ≠ 0 → c.dim+1=n) :
    ListCost (Arity (n+1))
      (m.natAbs • (sideFactor n • ticket (sideAt c))) (side t n (single c m)) := by
  by_cases u : m=0
  · rw [u,Finsupp.single_zero,map_zero];exact Paid.empty
  rw [side,AddMonoidHom.comp_apply,scaled_cell,map_zsmul]
  apply Paid.integer
  have g := draw_price c [tag t] (d:=n+1) (by rw [List.length_singleton,h u];omega)
  let P := fun v : List (Node Label) => Arity (n+1) v ∧ ∀ x ∈ v, sideAt c x
  have e : ListBound P (sideFactor n)
      (prismRaw id (flat center) (render n (single c (word [tag t])))) := by
    refine g.map _ ?_
    intro xs b
    have l : xs.length=n := b.1.trans (h u)
    have r := ListBound.prism id (flat center) xs
    rw [l] at r
    apply r.mono
    intro ys hy
    refine ⟨hy.length.trans (by rw [l]),?_⟩
    intro y m
    obtain ⟨z,hz,rfl|rfl⟩ := hy.source m
    · exact ⟨(b.2 _ hz).1,_,List.mem_singleton.mp (b.2 _ hz).2⟩
    exact ⟨(b.2 z hz).1,none,rfl⟩
  exact raw_price e _ (fun _ a => a.1) (fun _ a => a.2)

end FiniteOrderTools.Paths.Cube
