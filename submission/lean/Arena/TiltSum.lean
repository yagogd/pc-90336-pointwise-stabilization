import Arena.TiltIntegral

/-! Telescoping over one rectangle. The sums are signed integers, so
the common positive denominator may be cleared before summation. -/
namespace Arena.Slope

def accum (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => accum f n + f n

def total (p q : Nat) (f : Signed) : Int :=
  accum (fun j => accum (fun i => f (i,j)) p) q

theorem accum_sum (f g : Int → Int) (n : Nat) :
    accum (fun i => f i + g i) n = accum f n + accum g n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum,ih]; omega

theorem accum_scale (k : Int) (f : Int → Int) (n : Nat) :
    accum (fun i => k*f i) n = k*accum f n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum,ih,Int.mul_add]

theorem accum_const (a : Int) (n : Nat) : accum (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem accum_mono {f g : Int → Int} (h : ∀ i, f i ≤ g i) (n : Nat) :
    accum f n ≤ accum g n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => exact Int.add_le_add ih (h _)

theorem accum_advance (f : Int → Int) (n : Nat) :
    accum (fun i => f (i+1)-f i) n = f n-f 0 := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,Int.natCast_succ]; omega

theorem accum_back (f : Int → Int) (n : Nat) :
    accum (fun i => f (i-1)-f i) n = f (-1)-f (n-1) := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,Int.natCast_succ,Int.add_sub_cancel]; omega

theorem total_add (p q : Nat) (f g : Signed) :
    total p q (fun x => f x+g x) = total p q f + total p q g := by
  simp only [total,accum_sum]

theorem total_scale (p q : Nat) (k : Int) (f : Signed) :
    total p q (fun x => k*f x) = k*total p q f := by
  simp only [total,accum_scale]

theorem total_const (p q : Nat) (a : Int) : total p q (fun _ => a) = q*(p*a) := by
  simp only [total,accum_const]

theorem total_mono (p q : Nat) {f g : Signed} (h : ∀ x, f x ≤ g x) :
    total p q f ≤ total p q g :=
  accum_mono (fun j => accum_mono (fun i => h (i,j)) p) q

theorem total_flip (p q : Nat) (f : Signed) :
    total p q f = total q p (fun x => f (x.2,x.1)) := by
  induction q with
  | zero => simp [total,accum,accum_const]
  | succ q ih =>
    unfold total at *
    rw [accum,ih]
    simp only [accum,accum_sum]

variable {p q : Nat} {s t x y v w : Site} {F H : Signed} {l : Template} {k d : Int}

theorem Affine.x_inc (af : Affine p q v F) (x y : Int) :
    F (x+p,y) = F (x,y) + v.1 := by
  simpa only [moveBy,dot,Int.one_mul,Int.zero_mul,Int.add_zero,Int.mul_one,Int.mul_zero]
    using af (x,y) (1,0)

theorem Affine.flip (af : Affine p q v F) :
    Affine q p (v.2,v.1) (fun x => F (x.2,x.1)) := by
  intro x i
  have := af (x.2,x.1) (i.2,i.1)
  simp only [moveBy,dot] at this ⊢
  omega

theorem Affine.east (af : Affine p q v F) :
    total p q (fun x => F (E x) - F x) = q*v.1 := by
  have a (j : Int) : accum (fun i => F (i+1,j)-F (i,j)) p = v.1 := by
    have := accum_advance (fun x => F (x,j)) p
    have hh := af.x_inc 0 j
    rw [Int.zero_add] at hh
    omega
  simp only [total,E,a,accum_const]

theorem Affine.west (af : Affine p q v F) :
    total p q (fun x => F (W x) - F x) = q*(-v.1) := by
  have a (j : Int) : accum (fun i => F (i-1,j)-F (i,j)) p = -v.1 := by
    have := accum_back (fun x => F (x,j)) p
    have hh := af.x_inc (-1) j
    rw [show -1+(p:Int) = p-1 by omega] at hh
    omega
  simp only [total,W,a,accum_const]

theorem Affine.north (af : Affine p q v F) :
    total p q (fun x => F (N x) - F x) = p*v.2 := by
  rw [total_flip]; exact af.flip.east

theorem Affine.south (af : Affine p q v F) :
    total p q (fun x => F (S x) - F x) = p*(-v.2) := by
  rw [total_flip]; exact af.flip.west

end Arena.Slope
