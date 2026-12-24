import Arena.PointCross
import Arena.FortSearch

/-!
Repeated classes in a connected set. If every walk between two copies
of the same class has zero transverse displacement, all components have
uniformly bounded width. The bound is explicit and requires no periodicity
of the set itself.
-/
namespace Arena.Point

variable {P Q : Site → Prop} {p q : Nat} {x y z i j n : Site}

def Loop (P : Site → Prop) (p q : Nat) (i : Site) : Prop :=
  ∃ x, Reach P x (moveBy p q i x)

def Winds (P : Site → Prop) (p q : Nat) : Prop := ∃ i, i ≠ O ∧ Loop P p q i

def Narrow (P : Site → Prop) (n : Site) : Prop :=
  ∃ D : Nat, ∀ x y, Reach P x y → projection n y ≤ projection n x + D

def disp (p q : Nat) (i : Site) : Site := (i.1 * (p : Int), i.2 * (q : Int))

def normal (p q : Nat) (i : Site) : Site := (-i.2 * (q : Int), i.1 * (p : Int))

def neg (x : Site) : Site := (-x.1,-x.2)

theorem neg_ne (h : x ≠ O) : neg x ≠ O := by
  intro eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  apply h
  apply Prod.ext <;> simp only [neg,O] at * <;> omega

theorem projection_neg (n x : Site) : projection (neg n) x = -projection n x := by
  simp only [projection,neg,Int.neg_mul]; omega

theorem projection_move (n : Site) (p q : Nat) (i x : Site) :
    projection n (moveBy p q i x) = projection n x + projection n (disp p q i) :=
  projection_shift n x (disp p q i)

theorem move_back (p q : Nat) (i x : Site) :
    moveBy p q (neg i) (moveBy p q i x) = x := by
  apply Prod.ext <;> simp only [moveBy,neg,Int.neg_mul] <;> omega

theorem move_add (p q : Nat) (i j x : Site) :
    moveBy p q j (moveBy p q i x) = moveBy p q (shift i j) x := by
  apply Prod.ext <;> simp only [moveBy,shift,Int.add_mul] <;> omega

theorem same_rep (hp : 0 < p) (hq : 0 < q) (e : repOf p q x = repOf p q y) :
    ∃ i, moveBy p q i x = y := by
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  simp only [repOf] at h k
  have := residue_expand x.1 hp
  have := residue_expand y.1 hp
  have := residue_expand x.2 hq
  have := residue_expand y.2 hq
  refine ⟨(y.1/(p : Int)-x.1/(p : Int),y.2/(q : Int)-x.2/(q : Int)),?_⟩
  apply Prod.ext <;> simp only [moveBy,Int.sub_mul] <;> omega

theorem Periodic.compl (per : Periodic P p q) : Periodic (fun x => ¬ P x) p q :=
  fun x i => not_congr (per x i)

theorem Periodic.reduce (per : Periodic P p q) (hp : 0 < p) (hq : 0 < q) (x : Site) :
    P (repOf p q x) ↔ P x := by
  have a := per (repOf p q x) (x.1/(p:Int),x.2/(q:Int))
  simp only [moveBy,repOf,residue_expand _ hp,residue_expand _ hq] at a
  exact a.symm

theorem Reach.gate (a : Reach P x y) (n : Site) (t : Int)
    (lo : projection n x ≤ t) (hi : t ≤ projection n y) :
    ∃ z, Reach P x z ∧ t ≤ projection n z ∧ projection n z ≤ t + radius n := by
  induction a with
  | base h => exact ⟨x,.base h,hi,by omega⟩
  | @step u v a e h ih =>
    by_cases enough : t ≤ projection n u
    · exact ih enough
    · exact ⟨v,a.step e h,hi,by have := projection_step n e; omega⟩

/-- An elementary packing argument with disjoint intervals of projections. -/
theorem width_of_loops (hp : 0 < p) (hq : 0 < q)
    (loops : ∀ i, Loop P p q i → projection n (disp p q i) = 0)
    (a : Reach P x y) :
    projection n y ≤ projection n x + ((residuesBox p q).length + 1 : Nat) * ((radius n : Int)+1) := by
  let L := (residuesBox p q).length
  let D := (radius n : Int) + 1
  have pos : 0 < D := by unfold D; omega
  apply Int.le_of_not_gt
  intro wide
  have ex (k : Nat) : ∃ z, k ≤ L → Reach P x z ∧
      projection n x + k*D ≤ projection n z ∧ projection n z < projection n x + (k+1 : Int)*D := by
    by_cases h : k ≤ L
    · have lo : projection n x ≤ projection n x + k*D := by
        have := Int.mul_nonneg (show (0 : Int) ≤ k by omega) (Int.le_of_lt pos)
        omega
      have upper := Int.mul_le_mul_of_nonneg_right (show (k : Int) ≤ ((L+1 : Nat) : Int) by omega)
        (Int.le_of_lt pos)
      change projection n x + ((L+1 : Nat) : Int)*D < projection n y at wide
      obtain ⟨z,az,hz,uz⟩ := a.gate n _ lo (by omega)
      refine ⟨z,fun _ => ⟨az,hz,?_⟩⟩
      rw [Int.add_mul,Int.one_mul]
      unfold D at *
      omega
    · exact ⟨x, fun he => False.elim (h he)⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice ex
  let f (k : Nat) := repOf p q (z k)
  have unique : ((List.range (L+1)).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro k l hk hl lt eq
    have low := hz k (Nat.le_of_lt_succ (List.mem_range.mp hk))
    have high := hz l (Nat.le_of_lt_succ (List.mem_range.mp hl))
    obtain ⟨j,e⟩ := same_rep hp hq eq
    have w := low.1.symm.trans high.1
    have cmp := loops j ⟨_, e.symm ▸ w⟩
    have sz := Int.mul_le_mul_of_nonneg_right (show (k : Int)+1 ≤ (l : Int) by omega)
        (Int.le_of_lt pos)
    have mv : projection n (z l) = projection n (z k) + projection n (disp p q j) :=
      e ▸ projection_move n p q j (z k)
    omega
  have sub : (List.range (L+1)).map f ⊆ residuesBox p q := by
    intro t ht
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact repOf_mem hp hq _
  have bad := unique.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at bad
  exact Nat.not_succ_le_self _ bad

theorem narrow_of_loops (hp : 0 < p) (hq : 0 < q)
    (loops : ∀ i, Loop P p q i → projection n (disp p q i) = 0) : Narrow P n := by
  refine ⟨((residuesBox p q).length+1)*(radius n+1),?_⟩
  intro x y a
  simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] using width_of_loops hp hq loops a

theorem narrow_no_wind (hp : 0 < p) (hq : 0 < q) (none : ¬ Winds P p q) (n : Site) :
    Narrow P n := by
  apply narrow_of_loops hp hq
  intro i h
  have eq : i = O := Classical.byContradiction (fun ne => none ⟨i,ne,h⟩)
  simp [eq,O,disp,projection]

theorem Narrow.negate (h : Narrow P n) : Narrow P (neg n) := by
  obtain ⟨D,w⟩ := h
  refine ⟨D,?_⟩
  intro x y a
  rw [projection_neg,projection_neg]
  have := w y x a.symm
  omega

theorem winds_of_unbounded (hp : 0 < p) (hq : 0 < q)
    (infinite : ∀ r : Nat, ∃ y, Reach P x y ∧ r < radius y) :
    Winds P p q := by
  apply Classical.byContradiction
  intro none
  obtain ⟨a,wa⟩ := narrow_no_wind hp hq none (1,0)
  obtain ⟨d,wd⟩ := narrow_no_wind hp hq none (0,1)
  obtain ⟨y,h,far⟩ := infinite (radius x+a+d)
  have := wa _ _ h
  have := wa _ _ h.symm
  have := wd _ _ h
  have := wd _ _ h.symm
  simp only [projection,Int.one_mul,Int.zero_mul,radius] at *
  omega

theorem normal_ne (hp : 0 < p) (hq : 0 < q) (ne : i ≠ O) :
    normal p q i ≠ O := by
  intro eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [normal,O] at x y
  have a := (Int.mul_eq_zero.mp x).resolve_right (by omega)
  have d := (Int.mul_eq_zero.mp y).resolve_right (by omega)
  apply ne
  exact Prod.ext d (by simp only [O]; omega)

theorem normal_det (p q : Nat) (i j : Site) :
    projection (normal p q i) (disp p q j) = (p : Int) * q * determinant i j := by
  simp only [normal,disp,projection,determinant]
  grind

theorem det_parallel {i j k : Site} (ne : i ≠ O)
    (a : determinant i j = 0) (b : determinant i k = 0) : determinant j k = 0 := by
  have c : i.1 * determinant j k = j.1 * determinant i k - k.1 * determinant i j := by
    unfold determinant; grind
  have d : i.2 * determinant j k = j.2 * determinant i k - k.2 * determinant i j := by
    unfold determinant; grind
  simp only [a,b,Int.mul_zero,Int.sub_zero] at c d
  apply Classical.byContradiction
  intro h
  exact ne (Prod.ext ((Int.mul_eq_zero.mp c).resolve_right h)
    ((Int.mul_eq_zero.mp d).resolve_right h))

theorem loop_parallel (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (apart : ∀ z, P z → Q z → False) (a : Loop P p q i) (b : Loop Q p q j) :
    determinant i j = 0 := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact crossing hp hq per apart ha hb

/-- Both sides of a periodic partition that wind around the torus have
uniformly thin components with the same transverse direction. -/
theorem both_narrow (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (apart : ∀ z, P z → Q z → False) (wp : Winds P p q) (wq : Winds Q p q) :
    ∃ n, n ≠ O ∧ Narrow P n ∧ Narrow Q n := by
  obtain ⟨i,ni,a⟩ := wp
  obtain ⟨j,nj,b⟩ := wq
  refine ⟨normal p q i,normal_ne hp hq ni,?_,?_⟩
  · apply narrow_of_loops hp hq
    intro k h
    have rev {u v : Site} (x : determinant u v = 0) : determinant v u = 0 := by
      unfold determinant at *
      rw [Int.mul_comm v.1, Int.mul_comm v.2]
      omega
    have d := det_parallel nj (rev (loop_parallel hp hq per apart a b))
        (rev (loop_parallel hp hq per apart h b))
    rw [normal_det,d,Int.mul_zero]
  · apply narrow_of_loops hp hq
    intro k h
    rw [normal_det,loop_parallel hp hq per apart a h,Int.mul_zero]

end Arena.Point
