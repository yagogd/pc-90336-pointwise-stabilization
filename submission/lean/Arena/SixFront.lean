import Arena.SixGrid

/-! Every stabilizer of the transported two-grain configuration would
be strictly positive on every row, contradicting least action. -/
namespace Arena.Six

def Row (u : Field) (j : Int) := ∀ i : Int, 0 < u (i,j)

variable {u : Field}

/-- The two middle rows propagate together in either horizontal direction. -/
theorem middle (h : Stabilizer (add front source 2) u) : Row u 0 := by
  let P (x : Site) := 0 < u (x.1,0) ∧ 0 < u (x.1,1)
  have seed : P source := by
    have low := h (1,0)
    have high := h (1,1)
    simp [front,base,source,incoming,E,W,N,S,add] at low high
    change 0 < u (1,0) ∧ 0 < u (1,1)
    omega
  have move (x : Site) (hx : P x) (j : Int) (side : x.1 = j+1 ∨ x.1 = j-1) :
      0 < u (j,0) ∧ 0 < u (j,1) := by
    have low := h (j,0)
    have high := h (j,1)
    simp only [add,front,base,incoming,E,W,N,S] at low high
    have a : 0 < u (j+1,0) + u (j-1,0) := by
      rcases side with e|e <;> have t := hx.1 <;> rw [e] at t <;> omega
    have b : 0 < u (j+1,1) + u (j-1,1) := by
      rcases side with e|e <;> have t := hx.2 <;> rw [e] at t <;> omega
    by_cases par : j % 2 = 0 <;> simp [par] at low high <;> omega
  have hop (x : Site) (hx : P x) : P (E x) ∧ P (W x) ∧ P (N x) ∧ P (S x) :=
    ⟨move x hx (x.1+1) (by omega),move x hx (x.1-1) (by omega),hx,hx⟩
  exact fun i => (site_induction P seed hop (i,0)).1

/-- At height two, one horizontal neighbour supplies the missing chip.
At height zero, both horizontal neighbours and the next row can do so. -/
theorem pattern (i j d : Int) (dir : 0 < j ∧ d = 1 ∨ j < 0 ∧ d = -1) :
    front (i,j) = 3 ∨
      front (i+1,j) = 3 ∧ front (i-1,j) = 3 ∧
        (front (i,j) = 2 ∨ front (i,j+d) = 3 ∧ front (i+1,j+d) = 3) := by
  have e : (i+1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
  have w : (i-1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
  have m : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have t : 0 < j+d ↔ 0 < j := by omega
  simp only [front,base,e,w,t]
  rcases dir with ⟨s,rfl⟩|⟨s,rfl⟩
  · have nz : j % 3 = 2 → (j+1) % 3 = 0 := by omega
    rcases m with m|m|m <;> by_cases hi : i % 2 = 0 <;> simp [s,m,hi] <;> simp [nz m]
  · have sn : ¬ 0 < j := by omega
    have nz : j % 3 = 2 → (j+ -1) % 3 = 1 := by omega
    rcases m with m|m|m <;> by_cases hi : i % 2 = 0 <;> simp [sn,m,hi] <;> simp [nz m]

def Controlled (u : Field) (d : Int) : Prop :=
  ∀ i y : Int, (0 < y ∧ d = 1 ∨ y < 0 ∧ d = -1) →
    front (i,y) + incoming u (i,y) ≤ 4*u (i,y) + 3

theorem next_row (j d : Int) (h : Controlled u d)
    (dir : 0 < j ∧ d = 1 ∨ j < 0 ∧ d = -1) (prev : Row u (j-d)) : Row u j := by
  have bound (i y : Int) (hy : 0 < y ∧ d = 1 ∨ y < 0 ∧ d = -1) :
      front (i,y) + (u (i+1,y) + u (i-1,y) + u (i,y-d) + u (i,y+d)) ≤
      4*u (i,y) + 3 := by
    have b := h i y hy
    simp only [incoming,E,W,N,S] at b
    rcases dir with ⟨_,rfl⟩|⟨_,rfl⟩
    · omega
    · rw [show y - -1 = y + 1 by omega,show y + -1 = y - 1 by omega]; omega
  have three (i : Int) (hi : front (i,j) = 3) : 0 < u (i,j) := by
    have := bound i j dir
    have := prev i
    omega
  intro i
  rcases pattern i j d dir with hi | ⟨right,left,low⟩
  · exact three i hi
  have east := three _ right
  have west := three _ left
  have b := bound i j dir
  have back := prev i
  rcases low with two | ⟨forward,diagonal⟩
  · omega
  have up := bound (i+1) (j+d) (by omega)
  rw [show j+d-d = j by omega] at up
  have across := bound i (j+d) (by omega)
  omega

theorem impossible : Explodes (add front source 2) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨u,hu⟩ := odometer_of_not_explodes hn
  obtain ⟨⟨i,j⟩,eq⟩ := hu.has_zero
  have ctl (d : Int) : Controlled u d := by
    intro i y _
    have b := hu.1 (i,y)
    unfold add at b
    omega
  have both (n : Nat) : Row u n ∧ Row u (-(n:Int)) := by
    induction n with
    | zero => simpa using And.intro (middle hu.1) (middle hu.1)
    | succ n ih =>
      constructor
      · apply next_row _ 1 (ctl _) (by omega)
        rw [show (↑(n+1):Int)-1 = n by omega]
        exact ih.1
      · apply next_row _ (-1) (ctl _) (by omega)
        rw [show -(↑(n+1):Int) - -1 = - (n:Int) by omega]
        exact ih.2
  obtain ⟨a,b⟩ := both j.natAbs
  rcases (show (j.natAbs:Int) = j ∨ -(j.natAbs:Int) = j by omega) with e|e
  · rw [e] at a
    exact Nat.ne_of_gt (a i) eq
  · rw [e] at b
    exact Nat.ne_of_gt (b i) eq

theorem double : Explodes (add base source 2) := by
  rw [explodes_iff]
  rintro ⟨u,h⟩
  exact (explodes_iff.mp impossible) ⟨_,transport h⟩

#print axioms double
end Arena.Six
