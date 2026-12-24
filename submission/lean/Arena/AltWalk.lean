import Arena.AltGame
import Arena.FortSearch

/-! Finite walks of labelled incidences. Erasing a cycle does not assume
that the edge relation is deterministic. All displacement arithmetic is
over the physical integer labels carried by the incidences. -/
namespace Arena.Alt

variable {I E : Type}

inductive Game.Walk (g : Game I E) (d : I → E → Site) (R : I → E → Prop) :
    I → I → Nat → Site → Prop where
  | nil (i : I) : Walk g d R i i 0 O
  | cons {i j : I} (e : E) {n : Nat} {w : Site} :
    R i e → Walk g d R (g.next i e) j n w →
    Walk g d R i j (n+1) (shift (d i e) w)

variable {g : Game I E} {d : I → E → Site} {R : I → E → Prop}
    {i j k : I} {n m : Nat} {w v : Site}

theorem Game.Walk.imp (h : g.Walk d R i j n w) {S : I → E → Prop}
    (le : ∀ i e, R i e → S i e) : g.Walk d S i j n w := by
  induction h with
  | nil => exact .nil _
  | cons e h _ ih => exact .cons e (le _ _ h) ih

theorem Game.Walk.append (a : g.Walk d R i j n w) (b : g.Walk d R j k m v) :
    g.Walk d R i k (n+m) (shift w v) := by
  induction a with
  | nil => simpa only [Nat.zero_add, O_shift] using b
  | cons e h _ ih =>
    rw [Nat.succ_add, shift_assoc]
    exact .cons e h (ih b)

theorem Game.Walk.radius (a : g.Walk d R i j n w)
    {C : Nat} (bound : ∀ i e, Arena.radius (d i e) ≤ C) :
    Arena.radius w ≤ n * C := by
  induction a with
  | nil => simp [Arena.radius,O]
  | @cons i j e n w h _ ih =>
    apply Nat.le_trans (radius_add _ _)
    rw [Nat.succ_mul]
    have := bound i e
    omega

private theorem Game.Walk.factor (a : g.Walk d R i j n w) :
    ∃ f : Nat → I, f 0 = i ∧ ∀ r s, r ≤ s → s ≤ n →
      ∃ u v t, w = shift u (shift v t) ∧ g.Walk d R i (f r) r u ∧
        g.Walk d R (f r) (f s) (s-r) v ∧ g.Walk d R (f s) j (n-s) t := by
  induction a with
  | nil i =>
    refine ⟨fun _ => i, rfl, ?_⟩
    intro r s hrs hsn
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst r s
    exact ⟨O,O,O,rfl,.nil _, .nil _, .nil _⟩
  | @cons i j e n w h a ih =>
    obtain ⟨f, hf, ih⟩ := ih
    refine ⟨fun _n => Nat.casesOn _n i f, rfl, ?_⟩
    intro r s hrs hsn
    cases s with
    | zero =>
      have hr : r = 0 := by omega
      subst r
      exact ⟨O, O, shift (d i e) w, by rw [O_shift,O_shift], .nil _, .nil _, .cons e h a⟩
    | succ s =>
      simp only [Nat.succ_sub_succ_eq_sub]
      cases r with
      | zero =>
        obtain ⟨u,v,t,hw,a,b,c⟩ := ih 0 s (Nat.zero_le _) (by omega)
        rw [hf] at a b
        cases a
        simp only [O_shift] at hw
        subst w
        exact ⟨O, shift (d i e) v, t, by rw [O_shift,shift_assoc], .nil _,.cons e h b,c⟩
      | succ r =>
        obtain ⟨u,v,t,hw,first,b,c⟩ := ih r s (by omega) (by omega)
        subst w
        rw [Nat.succ_sub_succ_eq_sub]
        exact ⟨shift (d i e) u,v,t,by rw [shift_assoc],.cons e h first,b,c⟩

private theorem Game.duplicate (g : Game I E) (f : Nat → I) :
    ∃ r s, r < s ∧ s ≤ g.states.length ∧ f r = f s := by
  apply Classical.byContradiction
  intro no
  have unique : ((List.range (g.states.length+1)).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact no ⟨i, j, lt, Nat.le_of_lt_succ (List.mem_range.mp hj), eq⟩
  have sub : (List.range (g.states.length+1)).map f ⊆ g.states := by
    intro x _
    exact g.state_mem _
  have := unique.length_le_of_subset sub
  simp at this
  omega

/-- Cut an arbitrary short loop out of the first |I| steps. -/
theorem Game.Walk.erase (a : g.Walk d R i j n w) (long : g.states.length ≤ n) :
    ∃ k l u v, 0 < l ∧ l ≤ g.states.length ∧ w = shift u v ∧
      g.Walk d R k k l u ∧ g.Walk d R i j (n-l) v := by
  obtain ⟨f, _, fac⟩ := a.factor
  obtain ⟨r,s,hrs,hsn,he⟩ := g.duplicate f
  obtain ⟨x,u,y,hw,a,b,c⟩ := fac r s (by omega) (by omega)
  rw [← he] at b c
  refine ⟨f r,s-r,u,shift x y,by omega,by omega,?_,b,?_⟩
  · rw [hw, ← shift_assoc, shift_comm x u, shift_assoc]
  · rw [show n-(s-r)=r+(n-s) by omega]
    exact a.append c

theorem Game.loop (g : Game I E) (d : I → E → Site) (R : I → E → Prop)
    (P : I → Prop) (start : ∃ i, P i)
    (h : ∀ i, P i → ∃ e, P (g.next i e) ∧ R i e) :
    ∃ i l u, 0 < l ∧ l ≤ g.states.length ∧ g.Walk d R i i l u := by
  have ex (n : Nat) (i : I) (hi : P i) : ∃ j w, g.Walk d R i j n w := by
    induction n generalizing i with
    | zero => exact ⟨i,O,.nil _⟩
    | succ n ih =>
      obtain ⟨e,he,r⟩ := h _ hi
      obtain ⟨j,w,hw⟩ := ih _ he
      exact ⟨j,_,.cons e r hw⟩
  obtain ⟨i,hi⟩ := start
  obtain ⟨j,w,hw⟩ := ex g.states.length i hi
  obtain ⟨k,l,u,v,hl,hb,_,loop,_⟩ := hw.erase (Nat.le_refl _)
  exact ⟨k,l,u,hl,hb,loop⟩

/-- Nonpositive increments telescope, as do strictly positive increments. -/
theorem Game.Walk.reduced (a : g.Walk d R i j n w)
    (p : I → Int) (q : Site) (K c : Int)
    (h : ∀ i e, R i e → p i + c ≤ K * projection q (d i e) + p (g.next i e)) :
    p i + n*c ≤ K * projection q w + p j := by
  induction a with
  | nil => simp [projection, O]
  | @cons i j e n w he _ ih =>
    have := h i e he
    rw [projection_shift, Int.mul_add, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem Game.Walk.nonpos (a : g.Walk d R i i n w) (p : I → Int) (q : Site)
    (h : ∀ i e, R i e → projection q (d i e) + p (g.next i e) ≤ p i) :
    projection q w ≤ 0 := by
  have := a.reduced (fun i => -(p i)) q (-1) 0 (by
    intro i e he
    have := h i e he
    simp only [Int.neg_one_mul]
    omega)
  simp only [Int.neg_one_mul,Int.mul_zero] at this
  omega

theorem Game.Walk.pos (a : g.Walk d R i i n w) (p : I → Int) (q : Site)
    {K : Int} (hk : 0 < K) (hn : 0 < n)
    (h : ∀ i e, R i e → p i < K * projection q (d i e) + p (g.next i e)) :
    0 < projection q w := by
  have := a.reduced p q K 1 (by
    intro i e he
    have := h i e he
    omega)
  rw [Int.mul_one] at this
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hk)
  rw [Int.mul_zero]
  omega

end Arena.Alt
