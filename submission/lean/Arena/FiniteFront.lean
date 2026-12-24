import Arena.FiniteNormals

/-! A total slow offer is equivalent to a full front. Merely requiring
one active class gives a half-plane fort. Both kinds of support are
transported by the same small-normal lemma, preserving the distinction. -/

namespace Arena.Finite

open Alt

variable {b : Field} {p q : Nat} {n m u : Site} {F : Region} {lo hi : Int}
  {A : Cell p q → Prop} {v : Cell p q → Int}

def coast (hb : Stable b) (hp : 0 < p) (hq : 0 < q) :=
  (rowsFor hb p q).game hp hq

def jumps (_ : Cell p q) (e : Dir) : Site := Point.neg e.vec

def active (hp : 0 < p) (hq : 0 < q) (F : Region) (i : Cell p q) : Prop :=
  ∃ x, cell hp hq x = i ∧ F x = true

theorem jump_step (n : Site) (i : Cell p q) (x : Site) (e : Dir) :
    projection n (e.act x) = projection n x - score jumps n i e := by
  rw [Dir.act,projection_shift]
  simp only [score,jumps,Point.neg,projection,Int.mul_neg]
  omega

theorem coast_slow (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (fort : Fort b F) (low : ∀ x, F x = true → lo ≤ projection n x) :
    ∃ v, (coast hb hp hq).slow (active hp hq F) (score jumps n) v := by
  have pick (i : Cell p q) : ∃ t : Int, active hp hq F i →
      (∃ x, cell hp hq x = i ∧ F x = true ∧ projection n x = t) ∧
        ∀ x, cell hp hq x = i → F x = true → t ≤ projection n x := by
    by_cases h : active hp hq F i
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,⟨iy,fy⟩,le⟩ := min_at (fun y => cell hp hq y = i ∧ F y = true)
        (fun y => (projection n y - lo).toNat) x hx
      refine ⟨_,fun _ => ⟨⟨y,iy,fy,rfl⟩,?_⟩⟩
      intro z iz fz
      have := le z ⟨iz,fz⟩
      have := low z fz
      omega
    · exact ⟨0,fun e => False.elim (h e)⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice pick
  refine ⟨v,?_⟩
  intro i ai
  obtain ⟨x,ix,fx,ex⟩ := (hv i ai).1
  have qx : Quota (b x) (fun e => F (e.act x) = true) := by
    have eq : (fun y => miss (F y = true)) = outside F := by
      funext y
      unfold miss outside
      split <;> rfl
    apply (quota_at b (fun y => F y = true) x).mpr
    rw [eq]
    exact fort.2 x fx
  have bx : b i.val = b x := by rw [← ix]; exact per.reduce hp hq x
  simp only [coast,Rows.game,rowsFor]
  rw [bx]
  apply qx.mono
  intro e fe
  have nxt : cell hp hq (e.act i.val) = cell hp hq (e.act x) := by
    rw [← ix]; exact cell_next hp hq x e
  have a : active hp hq F (cell hp hq (e.act x)) := ⟨_,rfl,fe⟩
  have le := (hv _ a).2 _ rfl fe
  rw [nxt]
  refine ⟨a,?_⟩
  rw [jump_step n i x e] at le
  omega

theorem coast_cut (per : Axial b p q) {hb : Stable b} {hp : 0 < p} {hq : 0 < q}
    (slow : (coast hb hp hq).slow A (score jumps n) v) (inside : ∃ i, A i) :
    ∃ (F : Region) (lo hi : Int), Fort b F ∧ (∀ x, F x = true → lo ≤ projection n x) ∧
      ∀ x, A (cell hp hq x) → hi ≤ projection n x → F x = true := by
  classical
  obtain ⟨i,ai⟩ := inside
  let g := coast hb hp hq
  let c := projection n i.val - v i
  let P (x : Site) := A (cell hp hq x) ∧ c + v (cell hp hq x) ≤ projection n x
  let F : Region := fun x => decide (P x)
  obtain ⟨M,hm⟩ := finiteBound g.states (fun j => (v j).natAbs)
  have bd (j : Cell p q) := hm j (g.state_mem j)
  have member (x : Site) : F x = true ↔ P x := by simp [F]
  refine ⟨F,c-M,c+M,⟨⟨i.val,(member _).mpr ?_⟩,?_⟩,?_,?_⟩
  · unfold P
    rw [cell_rep]
    exact ⟨ai,by unfold c; omega⟩
  · intro x hx
    obtain ⟨ax,hx⟩ := (member x).mp hx
    have afford := slow _ ax
    simp only [coast,Rows.game,rowsFor] at afford
    have covered : Quota (b x) (fun e => P (e.act x)) := by
      have bx : b (cell hp hq x).val = b x := per.reduce hp hq x
      rw [← bx]
      apply Quota.mono afford
      intro e he
      change A (cell hp hq (e.act (cell hp hq x).val)) ∧
        score jumps n (cell hp hq x) e + v (cell hp hq (e.act (cell hp hq x).val)) ≤
          v (cell hp hq x) at he
      rw [cell_next] at he
      refine ⟨he.1,?_⟩
      rw [jump_step n (cell hp hq x) x e]
      omega
    have eq : outside F = (fun y => miss (P y)) := by
      funext y
      simp only [outside,member,miss]
      split <;> rfl
    rw [eq]
    exact (quota_at b P x).mp covered
  · intro x hx
    have := ((member _).mp hx).2
    have := bd (cell hp hq x)
    omega
  · intro x hx he
    apply (member _).mpr
    have := bd (cell hp hq x)
    exact ⟨hx,by omega⟩

theorem coast_total (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (ne : n ≠ O) : FullFront b n ↔
      ∃ v, (coast hb hp hq).slow (fun _ => True) (score jumps n) v := by
  constructor
  · rintro ⟨F,lo,hi,fort,low,full⟩
    obtain ⟨v,slow⟩ := coast_slow per hb hp hq fort low
    let a : Site := (n.1*p,n.2*q)
    have nonzero : a ≠ O := by
      intro h
      have x : n.1*p = 0 := congrArg Prod.fst h
      have y : n.2*q = 0 := congrArg Prod.snd h
      exact ne (Prod.ext ((Int.mul_eq_zero.mp x).resolve_right (by omega))
        ((Int.mul_eq_zero.mp y).resolve_right (by omega)))
    have all : active hp hq F = fun _ => True := by
      funext i
      apply propext
      refine iff_true_intro ?_
      obtain ⟨z,hz⟩ := Point.high_projection nonzero (hi - projection n i.val)
      refine ⟨moveBy p q z i.val,by rw [cell_move,cell_rep],full _ ?_⟩
      have eq : projection n (moveBy p q z i.val) = projection n i.val + projection a z := by
        simp only [moveBy,projection,a]
        grind
      rw [eq]
      omega
    rw [all] at slow
    exact ⟨v,slow⟩
  · rintro ⟨v,slow⟩
    obtain ⟨F,lo,hi,fort,low,full⟩ := coast_cut per slow ⟨cell hp hq O,trivial⟩
    exact ⟨F,lo,hi,fort,low,fun x => full x trivial⟩

theorem coast_transport {hb : Stable b} {hp : 0 < p} {hq : 0 < q}
    (compat : ∀ z ∈ fortSquare (labelScale p q), projection n z ≤ 0 → projection m z ≤ 0)
    (slow : (coast hb hp hq).slow A (score jumps n) v) :
    ∃ Y r, (∀ i, A i → Y i) ∧ (coast hb hp hq).slow Y (score jumps m) r := by
  refine slow_transport ?_ ?_ compat slow
  · intro i e
    cases e <;> simp [jumps,Dir.vec,Point.neg,radius]
  · simp [coast,Rows.game,labelScale]

theorem small_front (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (pos : 0 < projection n u) (front : FullFront b n) :
    ∃ m ∈ fortSquare (labelScale p q), 0 < projection m u ∧ FullFront b m := by
  have ne : n ≠ O := by intro e; simp [projection,e,O] at pos
  obtain ⟨m,mem,high,compat⟩ := small_normal (B := labelScale p q) (Nat.succ_pos _) pos
  have nz : m ≠ O := by intro e; simp [projection,e,O] at high
  obtain ⟨v,slow⟩ := (coast_total per hb hp hq ne).mp front
  obtain ⟨Y,r,all,ok⟩ := coast_transport compat slow
  have eq : Y = fun _ => True := funext (fun i => propext (iff_true_intro (all i trivial)))
  rw [eq] at ok
  exact ⟨m,mem,high,(coast_total per hb hp hq nz).mpr ⟨r,ok⟩⟩

theorem small_half (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (pos : 0 < projection n u) (front : HalfFort b n) :
    ∃ m ∈ fortSquare (labelScale p q), 0 < projection m u ∧ HalfFort b m := by
  obtain ⟨F,lo,fort,low⟩ := front
  obtain ⟨m,mem,high,compat⟩ := small_normal (B := labelScale p q) (Nat.succ_pos _) pos
  obtain ⟨v,slow⟩ := coast_slow per hb hp hq fort low
  obtain ⟨Y,r,inc,ok⟩ := coast_transport compat slow
  obtain ⟨x,hx⟩ := fort.1
  obtain ⟨G,L,_,fg,lg,_⟩ := coast_cut per ok ⟨_,inc _ ⟨x,rfl,hx⟩⟩
  exact ⟨m,mem,high,G,L,fg,lg⟩

end Arena.Finite
