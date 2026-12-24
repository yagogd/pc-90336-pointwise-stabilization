import Arena.TiltWall

/-! Record the integer label on each tight directed edge only. This is
a finite code under a gradient bound on the rounded field. -/
namespace Arena.Slope

variable {b : Field} {p q D : Nat} {s t x y v w : Site} {F H : Signed} {l l' : Template}
  {k d : Int}

def label (D : Nat) (l : Template) (k : Int) (F : Signed) (a : Edge) : Int :=
  if k*l a.1 a.2 = F a.2 - F a.1 then l a.1 a.2 else D+1

def key (p q D : Nat) (l : Template) (k : Int) (F : Signed) : List Int :=
  (edges p q).map (label D l k F)

def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (List.cons a)

theorem mem_words {α : Type} {alphabet xs : List α} (ok : ∀ a ∈ xs, a ∈ alphabet) :
    xs ∈ words alphabet xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a xs ih =>
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨a,ok _ (by simp),List.mem_map.mpr
      ⟨xs,ih (fun u mu => ok _ (by simp [mu])),rfl⟩⟩

def symbolList (D : Nat) : List Int :=
  (List.range (4*D+5)).map (fun i : Nat => (i:Int)-(3*D+3))

def allKeys (p q D : Nat) := words (symbolList D) (edges p q).length

theorem Fits.label_bound (fl : Fits l k F) (hk : 0 < k) (bd : SlopeBound (fun x => F x/k) D)
    (x y : Site) (e : Adj x y) : l x y ≤ D := by
  have a : 1*l x y ≤ F y/k - F x/k := fl.floor hk _ _ e
  have c : F y/k ≤ F x/k + D := bd _ _ e
  omega

theorem Fits.label_lower (fl : Fits l k F) (hk : 0 < k) (vl : Valid b l)
    (bd : SlopeBound (fun x => F x/k) D)
    (x y : Site) (e : Adj x y) : -(3*(D:Int)+3) ≤ l x y := by
  have h := vl x; unfold ValidAt at h
  have a := fl.label_bound hk bd x _ (.inl rfl)
  have c := fl.label_bound hk bd x _ (.inr (.inl rfl))
  have g := fl.label_bound hk bd x _ (.inr (.inr (.inl rfl)))
  have s := fl.label_bound hk bd x _ (.inr (.inr (.inr rfl)))
  rcases e with rfl|rfl|rfl|rfl <;> omega

theorem Fits.key_mem (fl : Fits l k F) (hk : 0 < k) (vl : Valid b l)
    (bd : SlopeBound (fun x => F x/k) D) (p q : Nat) :
    key p q D l k F ∈ allKeys p q D := by
  have length : (key p q D l k F).length = (edges p q).length := List.length_map _
  unfold allKeys; rw [← length]
  apply mem_words
  intro u m
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  have e := edges_adj ha
  have := fl.label_bound hk bd _ _ e
  have := fl.label_lower hk vl bd _ _ e
  apply List.mem_map.mpr
  refine ⟨(label D l k F a + (3*D+3)).toNat,List.mem_range.mpr ?_,?_⟩ <;>
    unfold label <;> split <;> omega

theorem map_match {α β : Type} {f g : α → β} {xs : List α} (e : xs.map f = xs.map g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.cons.injEq] at e
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact e.1
    · exact ih e.2 x m

theorem key_match (pl : TPeriodic p q l) (_pl' : TPeriodic p q l') (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v F) (ah : Affine p q w H)
    (fl : Fits l k F) (hk : 0 < k) (bd : SlopeBound (fun x => F x/k) D)
    (eq : key p q D l k F = key p q D l' d H) :
    ∀ x y, Tight l k F x y → d*l x y = H y - H x := by
  have same (a : Edge) (ma : a ∈ edges p q) :
      label D l k F a = label D l' d H a := map_match eq a ma
  have pairs := edges_all hp hq (fun x y => k*l x y = F y-F x → d*l x y = H y-H x)
    (by
      intro x y i e h
      rw [pl x y i e,inc_move af,inc_move ah]
      exact h) (by
      intro a ma h
      have m := same a ma
      have := fl.label_bound hk bd _ _ (edges_adj ma)
      unfold label at m
      rw [ite_eq_left h] at m
      split at m
      · rw [m]; assumption
      · omega)
  exact fun x y e => pairs x y e.1 e.2

theorem key_fixed (pl : TPeriodic p q l) (pl' : TPeriodic p q l') (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v F) (ah : Affine p q w H)
    (fl : Fits l k F) (hk : 0 < k) (bd : SlopeBound (fun x => F x/k) D)
    (eq : key p q D l k F = key p q D l' d H) :
    FixedOn l k F (fun x => k*H x + -d*F x) := by
  intro x y e
  have h := key_match pl pl' hp hq af ah fl hk bd eq x y e
  have a := e.2
  have a1 := congrArg (fun z => d*z) a
  have h1 := congrArg (fun z => k*z) h
  have mul : d*(k*l x y) = k*(d*l x y) := by grind
  rw [Int.mul_sub,mul] at a1
  rw [Int.mul_sub] at h1
  dsimp only; rw [Int.neg_mul,Int.neg_mul]; omega

end Arena.Slope
