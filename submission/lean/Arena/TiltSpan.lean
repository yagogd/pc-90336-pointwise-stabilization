import Arena.TiltSum

/-! All rational points of a valid cell have uniformly bounded coordinate
differences. The bound is independent of the labels and denominators. -/
namespace Arena.Slope

def span (p q : Nat) := 3*(p+q)
def radial (p q : Nat) := 2*p*q
def smallBox (p q : Nat) := radial p q * span p q + span p q

def Within (v : Site) (r : Nat) := v.1.natAbs ≤ r ∧ v.2.natAbs ≤ r

variable {b : Field} {p q : Nat} {s t x y v w : Site} {F H : Signed} {l : Template}
  {k d : Int}

theorem Valid.total (hl : Valid b l) (p q : Nat) :
    0 ≤ Slope.total p q (fun x => l x (E x)) + Slope.total p q (fun x => l x (W x)) +
      Slope.total p q (fun x => l x (N x)) + Slope.total p q (fun x => l x (S x)) + q*(p*3) := by
  have h := total_mono p q (f:=fun _ => 0)
    (g:=fun x => l x (E x)+l x (W x)+l x (N x)+l x (S x)+3)
    (fun x => by have := hl x; unfold ValidAt at this; omega)
  simp only [total_const,total_add,Int.mul_zero] at h
  exact h

theorem Fits.sums (fl : Fits l k F) (af : Affine p q v F) :
    k*total p q (fun x => l x (E x)) ≤ q*v.1 ∧
    k*total p q (fun x => l x (W x)) ≤ q*(-v.1) ∧
    k*total p q (fun x => l x (N x)) ≤ p*v.2 ∧
    k*total p q (fun x => l x (S x)) ≤ p*(-v.2) := by
  rw [← total_scale,← total_scale,← total_scale,← total_scale,
    ← af.east,← af.west,← af.north,← af.south]
  exact ⟨total_mono p q (fun x => fl _ _ (.inl rfl)),
    total_mono p q (fun x => fl _ _ (.inr (.inl rfl))),
    total_mono p q (fun x => fl _ _ (.inr (.inr (.inl rfl)))),
    total_mono p q (fun x => fl _ _ (.inr (.inr (.inr rfl))))⟩

theorem Member.diameter_same (m : Member p q l v k) (m' : Member p q l w k)
    (hp : 0 < p) (hq : 0 < q) (hl : Valid b l) (hk : 0 < k) :
    (v.1-w.1).natAbs ≤ k.natAbs*span p q ∧ (v.2-w.2).natAbs ≤ k.natAbs*span p q := by
  obtain ⟨F,af,fl⟩ := m
  obtain ⟨H,ah,fm⟩ := m'
  obtain ⟨e,u,n,s⟩ := fl.sums af
  obtain ⟨e',u',n',s'⟩ := fm.sums ah
  have r := Int.mul_nonneg (Int.le_of_lt hk) (hl.total p q)
  simp only [Int.mul_neg] at u u' s s'
  simp only [Int.mul_add] at r
  have a : k*((q:Int)*(p*3)) = q*(k*(3*p)) := by grind
  have c : k*((q:Int)*(p*3)) = p*(k*(3*q)) := by grind
  have x : v.1-w.1 ≤ k*(3*p) := by
    apply Int.le_of_mul_le_mul_left (a:=(q:Int)) _ (by omega)
    rw [Int.mul_sub,← a]; omega
  have x' : w.1-v.1 ≤ k*(3*p) := by
    apply Int.le_of_mul_le_mul_left (a:=(q:Int)) _ (by omega)
    rw [Int.mul_sub,← a]; omega
  have y : v.2-w.2 ≤ k*(3*q) := by
    apply Int.le_of_mul_le_mul_left (a:=(p:Int)) _ (by omega)
    rw [Int.mul_sub,← c]; omega
  have y' : w.2-v.2 ≤ k*(3*q) := by
    apply Int.le_of_mul_le_mul_left (a:=(p:Int)) _ (by omega)
    rw [Int.mul_sub,← c]; omega
  have hh : ((k.natAbs*span p q:Nat):Int) = k*(3*p) + k*(3*q) := by
    simp only [span,Int.natCast_mul,Int.natCast_add,Int.natAbs_of_nonneg (Int.le_of_lt hk),
      show ((3:Nat):Int) = 3 from rfl,Int.mul_add]
  have px := Int.mul_nonneg (Int.le_of_lt hk) (show (0:Int) ≤ 3*(p:Int) by omega)
  have py := Int.mul_nonneg (Int.le_of_lt hk) (show (0:Int) ≤ 3*(q:Int) by omega)
  omega

theorem IntegerCell.diameter (m : IntegerCell p q l v) (m' : Member p q l w k)
    (hp : 0 < p) (hq : 0 < q) (hl : Valid b l) (hk : 0 < k) :
    (k*v.1-w.1).natAbs ≤ k.natAbs*span p q ∧ (k*v.2-w.2).natAbs ≤ k.natAbs*span p q := by
  have mem := Member.scale m (Int.le_of_lt hk)
  rw [Int.mul_one] at mem
  exact mem.diameter_same m' hp hq hl hk

theorem IntegerCell.dist (m : IntegerCell p q l v) (m' : IntegerCell p q l w)
    (hp : 0 < p) (hq : 0 < q) (hl : Valid b l) :
    Within (vec v w) (span p q) := by
  have := Member.diameter_same m' m hp hq hl (by decide)
  simpa only [Within,vec,Int.natAbs_one,Nat.one_mul] using this

end Arena.Slope
