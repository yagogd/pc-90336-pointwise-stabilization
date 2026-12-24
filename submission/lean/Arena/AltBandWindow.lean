import Arena.AltCollar

/-! Bounded verification of a cylinder trial. Heights are recorded at the
section Z=0, centred at the value of the target at the origin. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def spanBound (D : Nat) (k : Int) := f.limit D (f.collar k) + f.width
def searchRadius (D : Nat) (k : Int) := f.reach 0 (f.spanBound D k)
def readTable (D : Nat) (k : Int) (g : Signed) (v : Field) (x : Site) :=
  (v (f.slice x):Int) - ↑(D*f.searchRadius D k) + g O
def amount (h : Signed) (i j : Int) := h (f.tr O j)-h (f.tr O i)

def localCheck (b : Field) (k : Int) (g h : Signed) (i j c : Int) (x : Site) : Bool :=
  (decide (f.collar k < (f.Y x).natAbs) || decide (h x = g x)) &&
  (decide (f.Y x < 0) || decide (j ≤ f.Y x) || decide (res b h x ≤ 3)) &&
  (decide (f.width < (f.Y x).natAbs) ||
    decide (h (f.tr x j) = h (f.tr x i) + c))

def trialCheck (b : Field) (D : Nat) (k : Int) (g h : Signed) (i j : Int) : Bool :=
  decide (↑(f.collar k) ≤ i) && decide (i < j) && decide (f.amount h i j ≤ 0) &&
  (fortSquare (f.searchRadius D k)).all (f.localCheck b k g h i j (f.amount h i j))

def tableCheck (b : Field) (D : Nat) (k : Int) (g h : Signed) : Bool :=
  (List.range (f.limit D (f.collar k) + 1)).any fun i =>
    (List.range (f.limit D (f.collar k) + 1)).any fun j =>
      f.trialCheck b D k g h i j

def risingTest (b : Field) (D : Nat) (k : Int) (g : Signed) : Bool :=
  (labelTables (2*(D*f.searchRadius D k)) (fortSquare (f.searchRadius D k))).any fun v =>
    f.tableCheck b D k g (f.readTable D k g v)

variable {f} {b : Field} {g h : Signed} {D : Nat} {k i j c : Int}

theorem read_cyl (f : Face) (D : Nat) (k : Int) (g : Signed) (v : Field) :
    Cyl f.T (f.readTable D k g v) := by
  intro x
  rw [readTable,readTable,slice_cyl]

theorem localCheck_iff (x : Site) :
    f.localCheck b k g h i j c x = true ↔
    ((f.Y x).natAbs ≤ f.collar k → h x = g x) ∧
    (0 ≤ f.Y x → f.Y x < j → At b h x) ∧
    ((f.Y x).natAbs ≤ f.width → h (f.tr x j) = h (f.tr x i) + c) := by
  simp only [localCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  unfold At res
  omega

theorem Trial.passes (u : f.Trial b k g h i j c) (D : Nat) :
    f.trialCheck b D k g h i j = true := by
  have hc : f.amount h i j = c := by
    have := u.seam O (by simp [Y_zero])
    unfold amount; omega
  simp only [trialCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hc]
  exact ⟨⟨⟨u.start,u.next⟩,u.drift⟩,fun x _ =>
    (localCheck_iff x).mpr ⟨u.same x,u.ok x,u.seam x⟩⟩

theorem trial_of_check (per : Axial b f.p f.q) (cg : Cyl f.T g) (ch : Cyl f.T h)
    (bound : j ≤ ↑(f.limit D (f.collar k))) (check : f.trialCheck b D k g h i j = true) :
    f.Trial b k g h i j (f.amount h i j) := by
  simp only [trialCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
  obtain ⟨⟨⟨start,lt⟩,drift⟩,ok⟩ := check
  have point (x : Site) (hx : (f.Y x).natAbs ≤ f.spanBound D k) :=
    (localCheck_iff (f.slice x)).mp (ok (f.slice x) ((mem_fortSquare ..).mpr (by
      have := f.slice_radius hx
      unfold radius at this; unfold searchRadius; omega)))
  refine ⟨ch,start,lt,drift,?_,?_,?_⟩
  · intro x hx
    have h := (point x (by unfold spanBound; omega)).1 (by rwa [slice_y])
    rwa [slice_eq _ ch,slice_eq _ cg] at h
  · intro x hx hy
    refine f.At_of_slice per ch ?_
    exact (point x (by unfold spanBound; omega)).2.1 (by rwa [slice_y]) (by rwa [slice_y])
  intro x hx
  have eq := (point x (by unfold spanBound; omega)).2.2 (by rwa [slice_y])
  have e (k : Int) : h (f.tr (f.slice x) k) = h (f.tr x k) :=
    f.slice_eq (f.tr_cyl ch k) x
  rwa [e,e] at eq

theorem rising_sound {e : Int} (per : Axial b f.p f.q) (law : f.Law g k e)
    (hk : 0 < k) (he : 0 ≤ e) (yes : f.risingTest b D k g = true) :
    f.BandLocal b g := by
  simp only [risingTest,tableCheck,List.any_eq_true,List.mem_range] at yes
  obtain ⟨v,_,i,_,j,le,ok⟩ := yes
  exact (trial_of_check per law.cyl (f.read_cyl D k g v) (by omega) ok).realize law hk he per

theorem Patch.table {H : Nat} (u : f.Patch b D H g h) (k : Int) :
    ∃ v ∈ labelTables (2*(D*f.searchRadius D k)) (fortSquare (f.searchRadius D k)),
      ∀ x, (f.Y x).natAbs ≤ f.spanBound D k → f.readTable D k g v x = h x := by
  obtain ⟨v,hv,eq⟩ := table_signed h (h O) (D*f.searchRadius D k) (f.searchRadius D k)
    (fun _ hx => bounded_diff u.slope hx)
  refine ⟨v,hv,?_⟩
  intro x hx
  have e := eq (f.slice x) (f.slice_radius hx)
  rw [slice_eq _ u.cyl,u.same O (by simp [Y_zero])] at e
  rw [readTable,e]
  omega

theorem rising_complete (per : Axial b f.p f.q) (hg : f.BandD b D g) (k : Int) :
    f.risingTest b D k g = true := by
  obtain ⟨j,hj,h,i,c,u,start,lt,hc,seam⟩ := hg.short per (f.collar k)
  obtain ⟨v,hv,eq⟩ := u.table k
  have ht : f.Trial b k g (f.readTable D k g v) i j c := by
    refine ⟨f.read_cyl _ _ _ _,start,lt,hc,?_,?_,?_⟩
    · intro x hx
      exact (eq x (by unfold spanBound; omega)).trans (u.same x hx)
    · intro x hx hy
      apply (u.phys.1 x).lift (eq x (by unfold spanBound; omega))
      intro y he
      have := f.Y_adj he
      exact Int.le_of_eq (eq y (by unfold spanBound; omega)).symm
    intro x hx
    rw [eq _ (by rw [Y_tr]; unfold spanBound; omega),eq _ (by rw [Y_tr]; unfold spanBound; omega)]
    exact seam x hx
  have check := ht.passes D
  simp only [risingTest,tableCheck,List.any_eq_true,List.mem_range]
  refine ⟨v,hv,i.toNat,by omega,j.toNat,by omega,?_⟩
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i),Int.toNat_of_nonneg (by omega : 0 ≤ j)]

end Arena.Alt.Face
