import Arena.AltSeam

/-! A repeated window with nonpositive height increment can be continued
forever. The period may be shorter than the range of a single edge. -/
namespace Arena.Alt.Face
open Arena.Slope

private def count (i j y : Int) := max 0 ((y-i)/(j-i))

private theorem count_zero {i j y : Int} (lt : i < j) (hy : y < j) : count i j y = 0 := by
  have := (Int.ediv_lt_iff_lt_mul (by omega : 0 < j-i)).mpr
    (by omega : y-i < 1*(j-i))
  unfold count; omega

private theorem count_down {i j y : Int} (lt : i < j) (hy : j ≤ y) :
    count i j (y+(i-j)) + 1 = count i j y := by
  have := (Int.le_ediv_iff_mul_le (by omega : 0 < j-i)).mpr
    (by omega : 1*(j-i) ≤ y-i)
  unfold count
  rw [show y+(i-j)-i = (y-i)+(-1)*(j-i) by omega,Int.add_mul_ediv_right _ _ (by omega)]
  omega

variable (f : Face)

private def tail (h : Signed) (i j c : Int) (x : Site) :=
  h (f.tr x (count i j (f.Y x)*(i-j))) + count i j (f.Y x)*c

variable {f} {h : Signed} {b : Field} {i j c : Int}

private theorem tail_below (h : Signed) (c : Int) (lt : i < j) {x : Site} (hx : f.Y x < j) :
    f.tail h i j c x = h x := by
  rw [tail,count_zero lt hx,Int.zero_mul,Int.zero_mul,tr_zero,Int.add_zero]

private theorem tail_down (lt : i < j) (seam : f.Seam h i j c)
    {x : Site} (hx : j-f.width ≤ f.Y x) :
    f.tail h i j c x = f.tail h i j c (f.tr x (i-j)) + c := by
  by_cases small : f.Y x < j
  · rw [tail_below h c lt small,tail_below h c lt (by rw [Y_tr]; omega)]
    exact seam.back (by omega)
  rw [tail,tail,Y_tr,←count_down lt (show j ≤ f.Y x by omega),tr_tr,
    Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul,
    Int.add_comm (i-j) (count i j (f.Y x+(i-j))*(i-j))]
  omega

private theorem tail_near (lt : i < j) (hj : 0 < j) (seam : f.Seam h i j c)
    {x : Site} (hx : f.Y x ≤ j+f.width) : f.tail h i j c x = h x := by
  suffices hh : ∀ n : Nat, ∀ z, (f.Y z).toNat = n → f.Y z ≤ j+f.width →
      f.tail h i j c z = h z from hh _ x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hz h
    by_cases small : f.Y z < j
    · exact tail_below _ c lt small
    rw [tail_down lt seam (by omega),ih (f.Y (f.tr z (i-j))).toNat
      (by rw [Y_tr]; omega) (f.tr z (i-j)) rfl (by rw [Y_tr]; omega)]
    exact (seam.back (by omega)).symm

theorem Seam.continue_up (seam : f.Seam h i j c) (per : Axial b f.p f.q)
    (lt : i < j) (hj : 0 < j) (hc : c ≤ 0) (cyl : Cyl f.T h)
    (ok : ∀ x, f.Y x < j → At b h x) (bd : ∃ K : Int, ∀ x, f.Y x < j → h x ≤ K) :
    ∃ u, Physical b u ∧ Cyl f.T u ∧ ∀ x, f.Y x < j → u x = h x := by
  let u := f.tail h i j c
  obtain ⟨K,hK⟩ := bd
  have all (n : Nat) (x : Site) (hx : (f.Y x).toNat = n) : At b u x ∧ u x ≤ K := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases small : f.Y x < j
      · have e : u x = h x := tail_below h c lt small
        refine ⟨(ok x small).lift e ?_,e.symm ▸ hK x small⟩
        intro y he
        have := f.Y_adj he
        exact Int.le_of_eq (tail_near lt hj seam (x:=y) (by omega)).symm
      obtain ⟨good,low⟩ := ih (f.Y (f.tr x (i-j))).toNat
        (by rw [Y_tr]; omega) (f.tr x (i-j)) rfl
      have e : u x = u (f.tr x (i-j)) + c := tail_down lt seam (by omega)
      refine ⟨transport (f.tr_per per (i-j)) good e ?_,by omega⟩
      intro y he
      have := f.Y_adj he
      exact tail_down lt seam (by omega)
  refine ⟨u,⟨fun x => (all _ x rfl).1,K,fun x => (all _ x rfl).2⟩,?_,
    fun _ e => tail_below h c lt e⟩
  intro x
  unfold u tail
  rw [Y_cyl,tr_shift,cyl]

/-- Continue only the upper half. No condition is imposed below the
shared collar, where a second independently continued half is used. -/
theorem Seam.half (seam : f.Seam h i j c) (per : Axial b f.p f.q)
    (lt : i < j) (hi : 0 ≤ i) (hc : c ≤ 0) (cyl : Cyl f.T h)
    (ok : ∀ x, 0 ≤ f.Y x → f.Y x < j → At b h x)
    (bd : ∃ K : Int, ∀ x, 0 ≤ f.Y x → f.Y x < j → h x ≤ K) :
    ∃ u, (∀ x, 0 ≤ f.Y x → At b u x) ∧ (∃ K : Int, ∀ x, 0 ≤ f.Y x → u x ≤ K) ∧
      Cyl f.T u ∧ ∀ x, f.Y x < j → u x = h x := by
  let u := f.tail h i j c
  obtain ⟨K,hK⟩ := bd
  have all (n : Nat) (x : Site) (hx : (f.Y x).toNat = n) (low : 0 ≤ f.Y x) :
      At b u x ∧ u x ≤ K := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases small : f.Y x < j
      · have e : u x = h x := tail_below h c lt small
        refine ⟨(ok x low small).lift e ?_,e.symm ▸ hK x low small⟩
        intro y he
        have := f.Y_adj he
        exact Int.le_of_eq (tail_near lt (by omega) seam (x:=y) (by omega)).symm
      obtain ⟨good,up⟩ := ih (f.Y (f.tr x (i-j))).toNat
        (by rw [Y_tr]; omega) (f.tr x (i-j)) rfl (by rw [Y_tr]; omega)
      have e : u x = u (f.tr x (i-j)) + c := tail_down lt seam (by omega)
      refine ⟨transport (f.tr_per per (i-j)) good e ?_,by omega⟩
      intro y he
      have := f.Y_adj he
      exact tail_down lt seam (by omega)
  refine ⟨u,fun x low => (all _ x rfl low).1,⟨K,fun x low => (all _ x rfl low).2⟩,?_,
    fun _ e => tail_below h c lt e⟩
  intro x
  unfold u tail
  rw [Y_cyl,tr_shift,cyl]

end Arena.Alt.Face
