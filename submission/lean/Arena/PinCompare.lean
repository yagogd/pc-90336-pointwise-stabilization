import Arena.PinTable

/-! Threshold comparisons of the proposed roof and one affine function
can be recorded exactly. The comparison uses the maximizing slope letter
and a single clipped projection. Even a redundant slope is allowed. -/
namespace Arena.Finite
open Alt Slope

variable {H h : Signed} {p q k P Q D : Nat} {n m v : Site} {V ns : List Site}

theorem Tabular.threshold (u : Tabular h) (V : List Site) (n : Site) :
    Tabular (fun x => decide (support V x - Arena.projection n x ≤ h x)) := by
  obtain ⟨ns,P,Q,D,hp,hq,hu⟩ := u
  obtain ⟨K,hK⟩ := hu.signed_bound hp hq
  let ms := planeNormals V ++ ((O::V).map (vec n) ++ ns)
  let d := D+K+1
  refine ⟨ms,P,Q,d,hp,hq,?_⟩
  intro x y s
  obtain ⟨a,ma,eq⟩ := support_hit V x
  have small : Same (planeNormals V) P Q d x y :=
    s.weaken (fun _ z => List.mem_append.mpr (.inl z)) (Nat.le_refl _)
  have ey := same_hit small (by unfold d; omega) ma eq
  have sub : ns ⊆ ms := fun _ e =>
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inr e)))
  have diff : vec n a ∈ ms := List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ma,rfl⟩))))
  have e := hu x y (s.weaken sub (by unfold d; omega))
  have cmp := (uniform_clip (r:=h x) s diff (by have := hK x; unfold d; omega)).2
  rw [pair_projection,pair_projection] at cmp
  simp only [eq,ey,← e,cmp]

theorem Shape.compare (sh : Shape V (p*q) H) (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v h) :
    Tabular (fun x => decide (H x ≤ h x)) := by
  let a := (p:Int)*q
  let n := liftSlope p q v
  have u := (affine_tabular hp hq af).combine sh.correction (· - ·)
  have e : (fun x => decide (H x ≤ h x)) =
      (fun x => decide (support V x - Arena.projection n x ≤
        (a*h x - dot n x) - (↑(p*q : Nat)*H x - support V x))) := by
    funext x
    have pos : 0 < a := Int.mul_pos (by omega) (by omega)
    have same : ((p*q:Nat):Int) = a := Int.natCast_mul ..
    have equiv : H x ≤ h x ↔ a*H x ≤ a*h x := by
      constructor
      · exact fun g => Int.mul_le_mul_of_nonneg_left g (Int.le_of_lt pos)
      · exact fun g => Int.le_of_not_gt (fun e => Int.not_le_of_gt (Int.mul_lt_mul_of_pos_left e pos) g)
    change decide _ = decide (support V x - dot n x ≤ _)
    rw [same]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [e]
  exact u.threshold V n

theorem Shape.equal (sh : Shape V (p*q) H) (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v h) (m : Int) :
    Tabular (fun x => decide (H x = h x + m)) := by
  have u := (sh.compare hp hq (af.plus m)).combine (sh.compare hp hq (af.plus (m-1)))
    (fun a b => a && !b)
  have eq : (fun x => decide (H x = h x+m)) =
      (fun x => decide (H x ≤ h x+m) && !decide (H x ≤ h x+(m-1))) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  rw [eq]
  exact u

#print axioms Shape.equal
end Arena.Finite
