import Arena.AltGrid
import Arena.Representatives

/-! The four physical quota incidences as a finite game. An offer is a
choice of at least b+1 directions. A slow potential provides actual
half-plane forts by cutting at class-dependent integer levels. -/
namespace Arena.Alt

variable {p q : Nat} {b : Field} {X Y n : Site} {B : Nat}

open scoped Classical

noncomputable def miss (P : Prop) : Nat := if P then 0 else 1

def Quota (a : Nat) (s : Dir → Prop) : Prop :=
  a + (miss (s .east) + miss (s .west) + miss (s .north) + miss (s .south)) ≤ 3

theorem Quota.mono {a : Nat} {s t : Dir → Prop} (h : Quota a s)
    (ht : ∀ e, s e → t e) : Quota a t := by
  have cmp (e : Dir) : miss (t e) ≤ miss (s e) := by
    have := ht e
    unfold miss
    split <;> split <;> simp_all
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (cmp _) (cmp _)) (cmp _)) (cmp _)) _) h

theorem quota_at (b : Field) (P : Site → Prop) (x : Site) :
    Quota (b x) (fun e => P (e.act x)) ↔
      b x + incoming (fun v => miss (P v)) x ≤ 3 := by
  simp only [Quota,incoming,Dir.act,Dir.vec,shift,E,W,N,S,Int.sub_eq_add_neg,Int.add_zero]

def rowsFor (hb : Stable b) (p q : Nat) : Rows p q where
  ok i s := Quota (b i.val) s
  mono _ _ _ h t := h.mono t
  total i := by simpa [Quota,miss] using hb i.val

def opposite (X Y n : Site) : Site :=
  (-(n.1*X.1+n.2*Y.1),-(n.1*X.2+n.2*Y.2))

theorem opposite_dot (X Y n x : Site) : projection (opposite X Y n) x =
    -(n.1*projection X x + n.2*projection Y x) := by
  simp only [projection,opposite]
  grind

theorem opposite_nonzero (indep : determinant X Y ≠ 0) (hn : 0 < n.1) :
    opposite X Y n ≠ O := by
  intro h
  have a := congrArg Prod.fst h
  have c := congrArg Prod.snd h
  simp only [opposite,O] at a c
  apply indep
  have eq : n.1 * determinant X Y = (n.1*X.1+n.2*Y.1)*Y.2 - (n.1*X.2+n.2*Y.2)*Y.1 := by
    unfold determinant; grind
  have az : n.1*X.1+n.2*Y.1 = 0 := by omega
  have cz : n.1*X.2+n.2*Y.2 = 0 := by omega
  rw [az,cz] at eq
  simp only [Int.zero_mul,Int.sub_zero] at eq
  exact (Int.mul_eq_zero.mp eq).resolve_left (by omega)

variable {hp : 0 < p} {hq : 0 < q} {hb : Stable b}

private theorem cut_fort (per : Axial b p q)
    {A : Cell p q → Prop} {v : Cell p q → Int}
    (off : ((rowsFor hb p q).game hp hq).slow A (score (jump X Y) n) v)
    {i : Cell p q} (inside : A i) :
    ∃ (F : Region) (lo hi : Int), Fort b F ∧
      (∀ x, F x = true → lo ≤ projection (opposite X Y n) x) ∧
      (∀ x, A (cell hp hq x) → hi ≤ projection (opposite X Y n) x → F x = true) := by
  let G := (rowsFor hb p q).game hp hq
  let a := opposite X Y n
  let c := projection a i.val - v i
  let P (x : Site) := A (cell hp hq x) ∧ c + v (cell hp hq x) ≤ projection a x
  let F : Region := fun x => decide (P x)
  obtain ⟨M,hm⟩ := finiteBound G.states (fun j => (v j).natAbs)
  have bd (j : Cell p q) := hm j (G.state_mem j)
  have member (x : Site) : F x = true ↔ P x := by simp [F]
  refine ⟨F,c-M,c+M,⟨⟨i.val,(member _).mpr ?_⟩,?_⟩,?_,?_⟩
  · unfold P
    rw [cell_rep]
    exact ⟨inside,by unfold c; omega⟩
  · intro x hx
    obtain ⟨ax,hx⟩ := (member x).mp hx
    have afford := off _ ax
    simp only [Rows.game,rowsFor] at afford
    have covered : Quota (b x) (fun e => P (e.act x)) := by
      have eq : b (cell hp hq x).val = b x := per.reduce hp hq x
      rw [← eq]
      apply Quota.mono afford
      intro e he
      change A (cell hp hq (e.act (cell hp hq x).val)) ∧
        score (jump X Y) n (cell hp hq x) e + v (cell hp hq (e.act (cell hp hq x).val))
          ≤ v (cell hp hq x) at he
      rw [cell_next] at he
      refine ⟨he.1, ?_⟩
      have eq' : projection a (e.act x) = projection a x - score (jump X Y) n (cell hp hq x) e := by
        rw [Dir.act,projection_shift]
        unfold a
        rw [opposite_dot X Y n e.vec]
        simp only [score,projection,jump,Int.sub_eq_add_neg]
      rw [eq']
      omega
    have match' : outside F = (fun y => miss (P y)) := by
      funext y
      simp only [outside,member,miss]
      split <;> rfl
    rw [match']
    exact (quota_at b P x).mp covered
  · intro x hx
    have := ((member x).mp hx).2
    have := bd (cell hp hq x)
    change c - M ≤ projection a x
    omega
  · intro x hx he
    apply (member x).mpr
    have := bd (cell hp hq x)
    exact ⟨hx,by change c + v _ ≤ projection (opposite X Y n) x; omega⟩

theorem noTotal_of_noFront (hp : 0 < p) (hq : 0 < q) (hb : Stable b)
    (per : Axial b p q) (no : ∀ n : Site, 0 < n.1 → ¬FullFront b (opposite X Y n)) :
    ((rowsFor hb p q).game hp hq).NoTotal (jump X Y) := by
  rintro n hn ⟨v,hv⟩
  obtain ⟨F,lo,hi,fr,fl,full⟩ := cut_fort per hv (i:=cell hp hq O) trivial
  exact no n hn ⟨F,lo,hi,fr,fl,fun x => full x trivial⟩

theorem noPartial_of_noHalfFort (hp : 0 < p) (hq : 0 < q) (hb : Stable b)
    (per : Axial b p q) (no : ∀ n : Site, 0 < n.1 → ¬HalfFort b (opposite X Y n)) :
    ((rowsFor hb p q).game hp hq).NoPartial (jump X Y) := by
  intro n hn A v hv i hi
  obtain ⟨F,lo,_,fr,fl,_⟩ := cut_fort per hv hi
  exact no n hn ⟨F,lo,fr,fl⟩

end Arena.Alt
