import HopfBounded

/-!
# An explicit bound on the number of BCH monomials

Write one bit for a bracket node and two bits for either leaf. The
resulting pre-order codes are prefix-free. A pair of trees with at
most n−1 leaves therefore fits in 3n−5 bits, including padding.
-/

namespace HaefligerThurston.Hopf.Dynkin

def code : Term → List Bool
  | .first => [false,false]
  | .second => [false,true]
  | .bracket u v => true :: (code u ++ code v)

lemma code_length (t : Term) : (code t).length + 1 = 3 * size t := by
  induction t with
  | first | second => rfl
  | bracket u v hu hv =>
    rw [code,List.length_cons,List.length_append,size]
    omega

lemma parse_code (u v : Term) (s t : List Bool)
    (e : code u ++ s = code v ++ t) : u = v ∧ s = t := by
  induction u generalizing v s t with
  | first => cases v <;> simp_all [code]
  | second => cases v <;> simp_all [code]
  | bracket x y hx hy =>
    cases v with
    | first | second => simp [code] at e
    | bracket a b =>
      rw [code,code,List.cons_append,List.cons_append,List.cons.injEq,
        List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,h⟩ := hx _ _ _ e.2
      obtain ⟨rfl,rfl⟩ := hy _ _ _ h
      exact ⟨rfl,rfl⟩

def binary (p : Term × Term) := code p.1 ++ code p.2

def pad (d : ℕ) (p : Term × Term) := binary p ++ List.replicate (d-(binary p).length) false

def encode (d : ℕ) (p : Term × Term) : Fin d → Bool := fun i => ((pad d p)[i.val]?).getD false

lemma encode_inj {p q : Term × Term} {d : ℕ}
    (hp : (binary p).length ≤ d) (hq : (binary q).length ≤ d)
    (e : encode d p = encode d q) : p = q := by
  have a : (pad d p).length = d := by
    rw [pad,List.length_append,List.length_replicate,Nat.add_sub_of_le hp]
  have b : (pad d q).length = d := by
    rw [pad,List.length_append,List.length_replicate,Nat.add_sub_of_le hq]
  have h : pad d p = pad d q := by
    apply List.ext_getElem (a.trans b.symm)
    intro i hi hj
    have k := congrFun e (⟨i,by omega⟩ : Fin d)
    change ((pad d p)[i]?).getD false = ((pad d q)[i]?).getD false at k
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at k
    exact k
  unfold pad binary at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨h₁,h₂⟩ := parse_code _ _ _ _ h
  exact Prod.ext h₁ (parse_code _ _ _ _ h₂).1

theorem sparse_length {n : ℕ} {ts : Terms} (h : Sparse n ts) :
    ts.length ≤ 2^(3*n-5) := by
  have hlen (p) (hp : p ∈ ts.map Prod.snd) : (binary p).length ≤ 3*n-5 := by
    obtain ⟨⟨q,u,v⟩,ht,rfl⟩ := List.mem_map.mp hp
    have e : size u + size v < n := (h.2 _ ht).2.2
    change (code u ++ code v).length ≤ _
    rw [List.length_append]
    have h₁ := code_length u
    have h₂ := code_length v
    omega
  have hm : ((ts.map Prod.snd).map (encode (3*n-5))).Nodup :=
    h.1.map_on (fun _ hp _ hq => encode_inj (hlen _ hp) (hlen _ hq))
  simpa using hm.length_le_card

theorem bounded_length (n : ℕ) : (bounded n).length ≤ 2^(3*n-5) :=
  sparse_length (bounded_sparse n)

theorem bounded_bch {n : ℕ} (h : 2 < n) :
    ∃ ts : Terms, ts.length ≤ 2^(3*n-5) ∧ Sparse n ts ∧ Normalized ts ∧ Evaluation.BCH n ts :=
  ⟨bounded n,bounded_length n,bounded_sparse n,bounded_normalized h,bounded_certificate n⟩

end HaefligerThurston.Hopf.Dynkin
