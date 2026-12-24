import Arena.TiltOrbit

/-! Integral support of every nonempty periodic template cell in
dimension two. The objective and the comparison point can both have
either sign. The row sums of the template play no role here. -/
namespace Arena.Slope

variable {p q : Nat} {s t x y z v w i j : Site} {F H : Signed} {l : Template} {k d : Int}

theorem FixedOn.orient (hh : FixedOn l k F H) (ah : Affine p q w H) (nw : w ≠ O)
    (t : Site) :
    ∃ u G, u ≠ O ∧ Affine p q u G ∧ FixedOn l k F G ∧ 0 ≤ dot u t := by
  by_cases a : 0 ≤ dot w t
  · exact ⟨_,_,nw,ah,hh,a⟩
  refine ⟨_,_,?_,ah.scale (-1),fun x y e => congrArg (fun z => (-1:Int)*z) (hh x y e),?_⟩
  · intro hx
    have := congrArg (fun u => dot u t) hx
    rw [dot_left,dot_symm O,dot_zero] at this; omega
  · rw [dot_left]; omega

/-- Among feasible points at least as good as the supplied one,
minimize the number of slack edges. -/
theorem Member.integer_ge (mem : Member p q l v k) (hp : 0 < p) (hq : 0 < q)
    (pl : TPeriodic p q l) (hk : 0 < k) (t : Site) :
    ∃ w, IntegerCell p q l w ∧ dot v t ≤ k * dot w t := by
  obtain ⟨f,af,lf⟩ := mem
  let P := fun (a : Site × Int × Signed) =>
    0 < a.2.1 ∧ Affine p q a.1 a.2.2 ∧ Fits l a.2.1 a.2.2 ∧
      a.2.1*dot v t ≤ k*dot a.1 t
  let u := fun (a : Site × Int × Signed) => freeCount p q l a.2.1 a.2.2
  obtain ⟨⟨w,d,F⟩,⟨hd,ag,lg,ge⟩,low⟩ := min_at P u (v,k,f) ⟨hk,af,lf,Int.le_refl _⟩
  dsimp only [u,P] at *
  rcases tangent_or_integral ag hp hq hd l with ⟨z,rfl⟩|⟨s,H,ns,ah,fh⟩
  · refine ⟨z,⟨_,ag.floor hd,lg.floor hd⟩,?_⟩
    rw [dot_left] at ge
    have q1 : k*(d*dot z t) = d*(k*dot z t) := by grind
    rw [q1] at ge
    exact Int.le_of_mul_le_mul_left ge hd
  · obtain ⟨a,G,na,aa,fa,pos⟩ := fh.orient ah ns t
    obtain ⟨M,N,hM,hN,fit,lt⟩ := step_to_wall hp hq pl ag lg aa na fa
    have adv : (M*d)*dot v t ≤ k*dot (shift (times M w) (times N a)) t := by
      rw [dot_symm (shift _ _) t,dot_shift,dot_times,dot_times,dot_symm t w,dot_symm t a]
      have h := Int.mul_le_mul_of_nonneg_left ge (Int.le_of_lt hM)
      have good := Int.mul_nonneg (Int.le_of_lt hk) (Int.mul_nonneg (Int.le_of_lt hN) pos)
      calc
        _ = M*(d*dot v t) := Int.mul_assoc ..
        _ ≤ M*(k*dot w t) := h
        _ = k*(M*dot w t) := by grind
        _ ≤ _ := by rw [Int.mul_add]; omega
    exact False.elim (Nat.not_le_of_gt lt
      (low (_,_,_) ⟨Int.mul_pos hM hd,ag.wall aa M N,fit,adv⟩))

theorem Member.integer (mem : Member p q l v k) (hp : 0 < p) (hq : 0 < q)
    (pl : TPeriodic p q l) (hk : 0 < k) : ∃ w, IntegerCell p q l w := by
  obtain ⟨w,h,_⟩ := mem.integer_ge hp hq pl hk O
  exact ⟨w,h⟩

theorem Member.integer_outside (mem : Member p q l v k) (hp : 0 < p) (hq : 0 < q)
    (pl : TPeriodic p q l) (hk : 0 < k) {m : Int} (above : k*m < dot v t) :
    ∃ w, IntegerCell p q l w ∧ m < dot w t := by
  obtain ⟨w,h,ge⟩ := mem.integer_ge hp hq pl hk t
  exact ⟨w,h,Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le above ge) (Int.le_of_lt hk)⟩

end Arena.Slope
