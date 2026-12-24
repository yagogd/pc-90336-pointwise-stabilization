import Arena.FiniteLinear

/-! Elimination of one variable by pairing lower and upper bounds. The row
coefficient is the sum of all occurrences, including oppositely signed ones.
A paired row is strict exactly when one of the source rows is strict. -/

namespace Arena.Linear

def coef (i : Nat) (r : Ineq) : Int :=
  sumTerms r.2.2 (fun j => if j = i then 1 else 0)

def drop (i : Nat) (r : Ineq) : Ineq :=
  (r.1,r.2.1,r.2.2.filter (fun t => decide (t.1 ≠ i)))

def assign (u : Nat → Int) (i : Nat) (t d : Int) (j : Nat) : Int :=
  if j = i then t else d * u j

def pair (i : Nat) (p n : Ineq) : Ineq :=
  (p.1 || n.1,sub (scale (coef i p) (drop i n).2) (scale (coef i n) (drop i p).2))

def lowers (i : Nat) (s : System) := s.filter (fun r => decide (0 < coef i r))
def uppers (i : Nat) (s : System) := s.filter (fun r => decide (coef i r < 0))
def independent (i : Nat) (s : System) := s.filter (fun r => decide (coef i r = 0))

def eliminate (i : Nat) (s : System) : System :=
  (independent i s).map (drop i) ++
    (lowers i s).flatMap (fun p => (uppers i s).map (pair i p))

variable {r n p : Ineq} {s : System} {i : Nat} {k d t : Int} {u : Nat → Int}

@[simp] theorem mem_lowers : r ∈ lowers i s ↔ r ∈ s ∧ 0 < coef i r := by
  simp [lowers]
@[simp] theorem mem_uppers : r ∈ uppers i s ↔ r ∈ s ∧ coef i r < 0 := by
  simp [uppers]
@[simp] theorem mem_independent : r ∈ independent i s ↔ r ∈ s ∧ coef i r = 0 := by
  simp [independent]

theorem mem_drop (hr : r ∈ s) (h : coef i r = 0) : drop i r ∈ eliminate i s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,mem_independent.mpr ⟨hr,h⟩,rfl⟩)

theorem mem_pair (hp : p ∈ lowers i s) (hn : n ∈ uppers i s) : pair i p n ∈ eliminate i s :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨n,hn,rfl⟩⟩)

private theorem sum_assign (xs : Terms) (u : Nat → Int) (i : Nat) (t d : Int) :
    sumTerms xs (assign u i t d) =
      sumTerms xs (fun j => if j = i then 1 else 0) * t +
      d * sumTerms (xs.filter (fun a => decide (a.1 ≠ i))) u := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [sum_cons,sum_cons,ih]
    by_cases h : a.1 = i
    · simp [assign,h,Int.add_mul]; omega
    · simp [assign,h,Int.mul_add,Int.mul_left_comm d a.2]; omega

theorem val_assign (i : Nat) (r : Ineq) (k : Int) (u : Nat → Int) (t d : Int) :
    val r.2 (d*k) (assign u i t d) =
      coef i r * t + d * val (drop i r).2 k u := by
  simp only [val,coef,drop,sum_assign,Int.mul_add,Int.mul_left_comm d r.2.1]
  omega

theorem val_split (i : Nat) (r : Ineq) (k : Int) (u : Nat → Int) :
    val r.2 k u = coef i r * u i + val (drop i r).2 k u := by
  have same : assign u i (u i) 1 = u := by
    funext j
    by_cases e : j = i <;> simp [assign,e]
  simpa only [same,Int.one_mul] using val_assign i r k u (u i) 1

@[simp] theorem val_pair (i : Nat) (p n : Ineq) (k : Int) (u : Nat → Int) :
    val (pair i p n).2 k u =
      coef i p * val (drop i n).2 k u - coef i n * val (drop i p).2 k u := by
  simp only [pair,val_sub,val_scale]

theorem Holds.pair (hp : Holds p k u) (hn : Holds n k u)
    (cp : 0 < coef i p) (cn : coef i n < 0) :
    Holds (Linear.pair i p n) k u := by
  have neg : 0 < -coef i n := by omega
  have sum := (Pass.mul hp neg).plus (Pass.mul hn cp)
  unfold Holds
  rw [val_pair]
  have e : -coef i n * val p.2 k u + coef i p * val n.2 k u =
      coef i p * val (drop i n).2 k u - coef i n * val (drop i p).2 k u := by
    rw [val_split i p,val_split i n]
    simp only [Int.neg_mul,Int.mul_add,Int.mul_left_comm (coef i p) (coef i n)]
    omega
  rw [e] at sum
  exact sum

theorem Feasible.eliminate (hs : Feasible s) (i : Nat) : Feasible (Linear.eliminate i s) := by
  obtain ⟨k,hk,u,ok⟩ := hs
  refine ⟨k,hk,u,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with free | linked
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp free
    obtain ⟨ha,zero⟩ := mem_independent.mp ma
    have := ok a ha
    unfold Holds at this
    rw [val_split i a,zero,Int.zero_mul,Int.zero_add] at this
    exact this
  · obtain ⟨p,mp,hpr⟩ := List.mem_flatMap.mp linked
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp hpr
    obtain ⟨hp,cp⟩ := mem_lowers.mp mp
    obtain ⟨hn,cn⟩ := mem_uppers.mp mn
    exact (ok p hp).pair (ok n hn) cp cn

def Uses (xs : List Nat) (r : Ineq) : Prop :=
  ∀ a ∈ r.2.2, a.1 ∈ xs

def Scoped (xs : List Nat) (s : System) : Prop :=
  ∀ r ∈ s, Uses xs r

variable {xs : List Nat}

theorem Uses.drop (h : Uses (i::xs) r) : Uses xs (Linear.drop i r) := by
  intro a ha
  obtain ⟨e,ne⟩ := List.mem_filter.mp ha
  exact (List.mem_cons.mp (h a e)).resolve_left (of_decide_eq_true ne)

theorem Uses.pair (hp : Uses (i::xs) p) (hn : Uses (i::xs) n) :
    Uses xs (Linear.pair i p n) := by
  intro a ha
  rcases List.mem_append.mp ha with l | r
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp l
    exact hn.drop b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp r
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hp.drop c hc

theorem Scoped.eliminate (h : Scoped (i::xs) s) : Scoped xs (Linear.eliminate i s) := by
  intro r hr
  rcases List.mem_append.mp hr with free | linked
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp free
    exact (h a (mem_independent.mp ma).1).drop
  · obtain ⟨p,mp,hpr⟩ := List.mem_flatMap.mp linked
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp hpr
    exact (h p (mem_lowers.mp mp).1).pair (h n (mem_uppers.mp mn).1)

end Arena.Linear
