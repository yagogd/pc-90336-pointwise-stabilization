import Arena.PointHistory

/-!
Finiteness and selection of phases, separately from any test of
realizability. The bounded-gradient argument is used solely for mathematical
necessity, and not to choose a search bound for an algorithm.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {f g h : Signed} {p q D : Nat} {n x y z u X Y v : Site}
variable {I J : Site → Prop} {dual : Bool} {K : Int}

def gauge (f : Signed) : Signed := fun x => f x-f O

def finiteProfiles (p q : Nat) (v : Site) (D : Nat) : List Signed :=
  let T := D*(p+q)
  (labelTables (2*T) (residuesBox p q)).map
    (fun f => phase p q v (fun x => (f x:Int)-T))

theorem gauge_mem (hp : 0 < p) (hq : 0 < q)
    (aff : Affine p q v f) (slope : SlopeBound f D) :
    gauge f ∈ finiteProfiles p q v D := by
  let T := D*(p+q)
  let a : Field := fun x => (f x-f O+T).toNat
  obtain ⟨k,mem,val⟩ := table_exists a (2*T) (residuesBox p q)
  refine List.mem_map.mpr ⟨k,mem,?_⟩
  funext x
  let y := repOf p q x
  have cmp : D*radius y ≤ T := Nat.mul_le_mul_left _ (rep_radius hp hq x)
  have up := slope.origin y
  have low := slope.close y O
  have eq : radius (vec y O) = radius y := by simp [vec,radius,O]
  rw [eq] at low
  have exact' : (k y:Int) = f y-f O+T := by
    rw [val y (repOf_mem hp hq x)]
    change (↑(min (f y-f O+T).toNat (2*T)) : Int) = f y-f O+T
    omega
  change (k y:Int)-T+dot v (cell p q x) = f x-f O
  have e : f x = f y + dot v (cell p q x) := aff.expand hp hq x
  omega

theorem finite_repeat {α : Type} (L : List α) (F : Nat → α) (mem : ∀ i, F i ∈ L) :
    ∃ i j, i < j ∧ j ≤ L.length ∧ F i = F j := by
  apply Classical.byContradiction
  intro no
  have nodup : ((List.range (L.length+1)).map F).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt same
    exact no ⟨i,j,lt,Nat.le_of_lt_succ (List.mem_range.mp hj),same⟩
  have sub : (List.range (L.length+1)).map F ⊆ L := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact mem i
  have bad := nodup.length_le_of_subset sub
  simp at bad
  omega

theorem gauge_difference (e : gauge f = gauge g) :
    ∀ x, g x - f x = g O - f O := by
  intro x
  have h := congrFun e x
  unfold gauge at h
  omega

/-- A fixed upper bound on the number of phase changes before some two
profiles differ by a constant. -/
theorem phase_repeat (hp : 0 < p) (hq : 0 < q) (F : Nat → Signed)
    (aff : ∀ i, Affine p q v (F i)) (bound : ∀ i, SlopeBound (F i) D)
    (mono : ∀ i x, F i x ≤ F (i+1) x)
    (strict : ∀ i, ∃ x, F i x < F (i+1) x) :
    ∃ i j, i < j ∧ j ≤ (finiteProfiles p q v D).length ∧
      ∃ K : Int, 0 < K ∧ ∀ x, F j x - F i x = K := by
  obtain ⟨i,j,lt,small,e⟩ := finite_repeat (finiteProfiles p q v D)
      (fun i => gauge (F i)) (fun i => gauge_mem hp hq (aff i) (bound i))
  have same := gauge_difference e
  obtain ⟨x,up⟩ := strict i
  have le (k : Nat) (h : i+1 ≤ k) : F (i+1) x ≤ F k x := by
    induction h with
    | refl => exact Int.le_refl _
    | step h ih => exact Int.le_trans ih (mono _ x)
  have := le j lt
  have := same x
  exact ⟨i,j,lt,small,_,by omega,same⟩

theorem offer_sink (valid : Signed → Prop)
    (hp : 0 < p) (hq : 0 < q) (start : ∃ f, valid f)
    (aff : ∀ f, valid f → Affine p q v f) (bound : ∀ f, valid f → SlopeBound f D)
    (rise : ∀ f g, valid f → Up b p q X Y dual f g → valid g)
    (block : ∀ f, valid f → ¬ TotalOffer (res b f) p q X Y dual) :
    ∃ f, valid f ∧ ¬ SOffer (res b f) p q X Y dual := by
  apply Classical.byContradiction
  intro no
  have ex (w : Subtype valid) : ∃ u : Subtype valid, Up b p q X Y dual w.val u.val := by
    have partial' : SOffer (res b w.val) p q X Y dual :=
      Classical.byContradiction (fun h => no ⟨w.val,w.property,h⟩)
    obtain ⟨I,ne,ok⟩ := partial'
    have move : Up b p q X Y dual w.val (raise w.val (Indexed p q I)) := ⟨I,ne,ok,rfl⟩
    exact ⟨⟨_,rise _ _ w.property move⟩,move⟩
  obtain ⟨next',step⟩ := Classical.axiomOfChoice ex
  obtain ⟨z,hz⟩ := start
  let path : Nat → Subtype valid := Nat.rec (motive:=fun _ => Subtype valid)
    ⟨z,hz⟩ (fun _ q => next' q)
  let F (i : Nat) := (path i).val
  have good (i : Nat) : valid (F i) := (path i).property
  have move (i : Nat) : Up b p q X Y dual (F i) (F (i+1)) := step (path i)
  obtain ⟨i,j,lt,_,k,pos,same⟩ := phase_repeat hp hq F (fun i => aff _ (good i))
    (fun i => bound _ (good i)) (fun i => (move i).le) (fun i => (move i).strict)
  have history (t : Nat) (ht : i ≤ t) : History b p q X Y dual (F i) (F t) := by
    induction ht with
    | refl => exact .start
    | step _ ih => exact ih.next (move _)
  have bad := (history j (Nat.le_of_lt lt)).total hp hq (aff _ (good i)) pos same
  exact block _ (good i) bad

theorem nonnegative_sink (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (aff : Affine p q v f) (no : ¬ SOffer (res b f) p q X Y dual) (x : Site) :
    0 ≤ res b f x := by
  apply Int.le_of_not_gt
  intro h
  let I (r : Site) := r = repOf p q x
  have any (n : Site) : SSide (res b f) p q n Y I (fun _ => 0) := by
    refine ⟨fun _ => 0,?_⟩
    intro y hy
    obtain ⟨i,e⟩ := same_rep hp hq (show repOf p q y = repOf p q x from hy)
    have neg : res b f y < 0 := by rw [← aff.res per y i,e]; exact h
    let P := Allowed p q n Y I (fun _ => 0) (fun _ => 0) y
    have := off_le_one P (E y)
    have := off_le_one P (W y)
    have := off_le_one P (N y)
    have := off_le_one P (S y)
    change res b f y + (incoming (off P) y : Int) ≤ 3
    unfold incoming
    omega
  exact no ⟨I,⟨x,rfl⟩,_,any X,fun _ => any (neg X)⟩

theorem data_of_nonnegative (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (aff : Affine p q v f) (good : Good b f) (nonneg : ∀ x, 0 ≤ res b f x) :
    PhaseData b (fun x => (res b f x).toNat) p q f := by
  refine ⟨hp,hq,?_,?_,?_⟩
  · intro x
    have := good_res_iff.mp good x
    change (res b f x).toNat ≤ 3
    omega
  · intro x i j
    exact congrArg Int.toNat (aff.res per x (i,j))
  · intro x
    exact (Int.toNat_of_nonneg (nonneg x)).symm

theorem data_of_sink (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (aff : Affine p q v f) (good : Good b f) (no : ¬ SOffer (res b f) p q X Y dual) :
    ∃ c, PhaseData b c p q f ∧ Recurrent c ∧ ¬ ReverseOffer c p q X Y dual := by
  have data := data_of_nonnegative hp hq per aff good (nonnegative_sink hp hq per aff no)
  have forbidden := mt (signed_iff data.residual).mpr no
  exact ⟨_,data,recurrent_of_no_offer data.per hp hq forbidden,forbidden⟩

end Arena.Point
