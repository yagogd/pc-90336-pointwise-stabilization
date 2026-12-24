import Arena.FiniteCross
import Arena.Cold

/-! A finite activation certificate gives narrow barriers in every fort.
Working backwards from each activated site in a fort takes at most t
nearest-neighbour steps to reach the original seed. Successive translates
of the same certificate keep all paths inside a strip of half-width r+t. -/

namespace Arena.Finite
open Arena.Point

variable {b : Field} {F : Region} {s : List Site} {p q r t : Nat} {x y : Site}

def band (F : Region) (c : Int) (d : Nat) (x : Site) : Prop :=
  F x = true ∧ (x.1 - c).natAbs ≤ d

private theorem parent (hf : Fort b F) (hx : F x = true)
    (h : 4 ≤ b x + incoming (binary b s t) x) :
    ∃ y, Adj x y ∧ F y = true ∧ binary b s t y = 1 := by
  apply Classical.byContradiction
  intro hn
  have cmp (y : Site) (hy : Adj x y) : binary b s t y ≤ outside F y := by
    have := binary_le_one b s t y
    by_cases inF : F y = true
    · have hne : binary b s t y ≠ 1 := fun e => hn ⟨y,hy,inF,e⟩
      simp only [outside,inF,↓reduceIte]
      omega
    · simpa only [outside,ite_eq_right inF]
  have i : incoming (binary b s t) x ≤ incoming (outside F) x :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cmp _ (.inl rfl)) (cmp _ (.inr (.inl rfl))))
      (cmp _ (.inr (.inr (.inl rfl))))) (cmp _ (.inr (.inr (.inr rfl))))
  have := hf.2 x hx
  omega

/-- A binary activation at a member of F forces contact with the seed
without leaving F. The horizontal displacement is at most the time. -/
theorem retreat (hf : Fort b F) (hx : F x = true) (h : binary b s t x = 1) :
    ∃ y ∈ s, Reach (band F x.1 t) x y := by
  induction t generalizing x with
  | zero =>
    have mem : x ∈ s := by simpa [binary] using h
    exact ⟨x,mem,.base ⟨hx,by omega⟩⟩
  | succ t ih =>
    simp only [binary] at h
    split at h
    · rename_i hfire
      rcases hfire with old|en
      · obtain ⟨y,hy,a⟩ := ih hx old
        exact ⟨y,hy,a.mono (fun _ hz => ⟨hz.1,Nat.le_succ_of_le hz.2⟩)⟩
      obtain ⟨u,e,hu,act⟩ := parent hf hx en
      obtain ⟨y,hy,a⟩ := ih hu act
      have inside (z : Site) (hz : band F u.1 t z) : band F x.1 (t+1) z := by
        obtain ⟨f,d⟩ := hz
        refine ⟨f,?_⟩
        rcases e with rfl|rfl|rfl|rfl <;> simp only [E,W,N,S] at d <;> omega
      exact ⟨y,hy,((Reach.base (P := band F x.1 (t+1)) (x := x) ⟨hx,by omega⟩).step e
        (inside u a.start)).trans (a.mono inside)⟩
    · contradiction

private theorem translated (hf : Fort b F) (per : Axial b p q) (i : Site) :
    Fort b (fun x => F (moveBy p q i x)) := by
  obtain ⟨x,hx⟩ := hf.1
  refine ⟨⟨(x.1-i.1*p,x.2-i.2*q),by simpa [moveBy]⟩,?_⟩
  intro z hz
  have h := hf.2 (moveBy p q i z) hz
  have eq : b (moveBy p q i z) = b z := per z i.1 i.2
  rw [eq] at h
  change b z + incoming (fun y => outside F (shift y (i.1*p,i.2*q))) z ≤ 3
  rw [shift_inc]
  exact h

private theorem mapReach {P Q : Site → Prop} (a : Reach P x y) (i : Site)
    (h : ∀ z, P z → Q (moveBy p q i z)) :
    Reach Q (moveBy p q i x) (moveBy p q i y) := by
  induction a with
  | base h0 => exact .base (h _ h0)
  | step _ e h0 ih => exact ih.step (adj_move e _ _ _) (h _ h0)

private theorem next (hf : Fort b F) (per : Axial b p q)
    (test : testSquare b p q r t = true) (c j d : Int) (dir : d = 1 ∨ d = -1)
    (hx : x ∈ fortSquare r) (fx : F (moveBy p q (c,j) x) = true) :
    ∃ y ∈ fortSquare r, Reach (band F (c*p) (r+t)) (moveBy p q (c,j) x)
      (moveBy p q (c,j+d) y) := by
  let i : Site := (c,j+d)
  let u := moveBy p q (0,-d) x
  have back : moveBy p q i u = moveBy p q (c,j) x := by
    apply Prod.ext <;> simp only [moveBy,i,u,Int.neg_mul,Int.zero_mul,Int.add_mul] <;> omega
  have dir' : ((0,-d) : Site) ∈ fourMoves := by
    rcases dir with rfl|rfl <;> decide
  have act : binary b (fortSquare r) t u = 1 :=
    ((testSquare_spec _ _ _ _ _).mp test).2.2 _ dir' x hx
  have fx' : F (moveBy p q i u) = true := by rw [back]; exact fx
  obtain ⟨y,hy,a⟩ := retreat (translated hf per i) fx' act
  refine ⟨y,hy,?_⟩
  rw [← back]
  apply mapReach a i
  intro z hz
  have hx' := ((mem_fortSquare _ _).mp hx).1
  obtain ⟨f,dz⟩ := hz
  refine ⟨f,?_⟩
  simp only [i,u,moveBy,Int.zero_mul] at dz ⊢
  omega

private theorem along (hf : Fort b F) (per : Axial b p q)
    (test : testSquare b p q r t = true) (c : Int)
    (hx : x ∈ fortSquare r) (fx : F (moveBy p q (c,0) x) = true) (j : Int) :
    ∃ y ∈ fortSquare r, Reach (band F (c*p) (r+t)) (moveBy p q (c,0) x)
      (moveBy p q (c,j) y) := by
  let P (k : Site) := ∃ y ∈ fortSquare r, Reach (band F (c*p) (r+t)) (moveBy p q (c,0) x)
      (moveBy p q (c,k.2) y)
  have init : P O := by
    have := ((mem_fortSquare _ _).mp hx).1
    exact ⟨x,hx,.base ⟨fx,by simp only [moveBy]; omega⟩⟩
  have adv (k : Site) (hk : P k) (d : Int) (hd : d = 1 ∨ d = -1) : P (k.1,k.2+d) := by
    obtain ⟨y,hy,a⟩ := hk
    obtain ⟨z,hz,g⟩ := next hf per test c k.2 d hd hy a.finish.1
    exact ⟨z,hz,a.trans g⟩
  refine site_induction P init ?_ (0,j)
  intro k hk
  exact ⟨hk,hk,adv k hk 1 (.inl rfl),by
    simpa only [S,Int.sub_eq_add_neg] using adv k hk (-1) (.inr rfl)⟩

/-- The height of the strip crossing is arbitrary. The half-width is
explicit and uses the time of a *single* activation certificate. -/
theorem span (hf : Fort b F) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (test : testSquare b p q r t = true) (c i j : Int) :
    ∃ l h : Site, l.2 < i ∧ j < h.2 ∧ Reach (band F (c*p) (r+t)) l h := by
  have hits := (activates_iff_hits _ _).mp (testSquare_activates per hp hq test)
  obtain ⟨x,hx,fx⟩ := hits _ (translated hf per (c,0))
  let m := min (i-r-1) 0
  let n := max (j+r+1) 0
  obtain ⟨y,hy,a⟩ := along hf per test c hx fx m
  obtain ⟨z,hz,d⟩ := along hf per test c hx fx n
  refine ⟨_,_,?_,?_,a.symm.trans d⟩
  · have := ((mem_fortSquare _ _).mp hy).2
    have e := Int.mul_le_mul_of_nonpos_left (show m ≤ 0 by unfold m; omega) (show (1 : Int) ≤ q by omega)
    simp only [moveBy, Int.mul_one] at e ⊢
    unfold m at *
    omega
  · have := ((mem_fortSquare _ _).mp hz).2
    have e := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ q by omega) (show 0 ≤ n by unfold n; omega)
    simp only [moveBy, Int.mul_one] at e ⊢
    unfold n at *
    omega

/-- Bound on the horizontal displacement of *any* path avoiding a fort. -/
theorem horizontal (hf : Fort b F) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (test : testSquare b p q r t = true)
    (path : Reach (fun z => ¬ F z = true) x y) :
    y.1 - x.1 ≤ (2*(r+t)+p : Nat) := by
  apply Int.le_of_not_gt
  intro far
  let a := x.1 + ((r+t : Nat) : Int)
  let c := a / p + 1
  apply crossing path (Q := band F (c*p) (r+t)) (fun _ h n => n h.1) _ (span hf per hp hq test c)
  intro z hz
  have := residue_expand a hp
  have := residue_lt a hp
  have d := hz.2
  simp only [c,Int.add_mul,Int.one_mul] at d
  unfold a at *
  omega

end Arena.Finite
