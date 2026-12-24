import Arena.PinCheck
import Arena.PointWallConsistent

/-!
A finite family of masks for a single tangent panel. The mandatory
cone is inserted literally, including the part in the exceptional
disk. Only agreement at infinity is used for the actual patch.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt Arena.Finite

def wallTables (ns : List Site) (W D : Nat) : List Table :=
  tables 1 (fortSquare (atlasBound ns W W D))

def wallBit (ns : List Site) (W D N : Nat) (e : Panel) (t : Table) : Region :=
  fun x => (decide ((N:Int) ≤ projection e.X x) && decide ((N:Int) ≤ projection e.Y x)) ||
    decide (0 < atlasRead ns W W D t x)

def Fits (H : Signed) (bits : Region) (e : Panel) (C : Region) : Prop :=
  Alt.Trace.Exterior fun x => C x = true →
    e.i < projection e.X x ∧ e.j < projection e.Y x ∧ H x = e.f x + e.m ∧
    ∀ y, Adj x y → C y ≠ true → e.f y + (e.m+1) ≤ Alt.Trace.marked H bits y

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J d N R W P Q G : Nat} {X Y z : Site} {i j M L m : Int}
  {e : Panel} {bits C : Region} {ns : List Site} {t : Table}

theorem wallBit_iff (ns : List Site) (W D N : Nat) (e : Panel) (t : Table) (x : Site) :
    wallBit ns W D N e t x = true ↔ Cone e.X e.Y N x ∨ 0 < atlasRead ns W W D t x := by
  simp only [wallBit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Cone]

theorem wallBit_cone (ns : List Site) (W D N : Nat) (e : Panel) (t : Table)
    (x : Site) (hx : Cone e.X e.Y N x) : wallBit ns W D N e t x = true :=
  (wallBit_iff ..).mpr (.inl hx)

theorem wallBit_uniform (e : Panel) (t : Table) (lt : N < D) (mx : e.X ∈ ns) (my : e.Y ∈ ns) :
    Uniform ns W W D (wallBit ns W D N e t) := by
  intro x y he
  have sm : (N:Int).natAbs < D := by omega
  apply Bool.eq_iff_iff.mpr
  rw [wallBit_iff,wallBit_iff]
  unfold Cone
  rw [(uniform_clip he mx sm).1,(uniform_clip he my sm).1,uniform_read ns W W D t _ _ he]

theorem Fits.local (fit : Fits H bits e C) (peak : FinitePeak b e.f e.X e.Y)
    (real : ∃ F, Local b F ∧ Alt.Trace.Exterior (fun x => F x = Alt.Trace.marked H bits x)) :
    TailLocal b (Alt.Trace.marked H (fun x => bits x || C x)) := by
  obtain ⟨F,loc,K,eF⟩ := real
  obtain ⟨J,ok⟩ := fit
  have t := peak.tail (U:=fun x => C x = true) (m:=e.m) (i:=min e.i e.j) loc
    (by
      refine ⟨J+K+1,?_⟩
      intro x hx cx
      obtain ⟨a,d,eq,edge⟩ := ok x (by omega) cx
      refine ⟨by unfold depth; omega,?_,?_⟩
      · rw [eF x (by omega)]
        unfold Alt.Trace.marked
        omega
      · intro y adj out
        rw [eF y (by have := radius_adj adj.symm; omega)]
        exact edge _ adj out)
  apply t.congr
  refine ⟨J+K,fun x hx => ?_⟩
  rw [eF x (by omega)]
  by_cases cx : C x = true
  · have eq := (ok _ (by omega) cx).2.2.1
    rw [ite_eq_left cx]
    unfold Alt.Trace.marked
    cases ex : bits x <;> simp only [cx,ex,Bool.or_true,Bool.toNat_true,Bool.toNat_false,
      Int.natCast_one,Int.natCast_zero] <;> omega
  · rw [ite_eq_right cx]
    simp [Alt.Trace.marked,Bool.eq_false_iff.mpr cx]

private theorem raised_fits {U : Site → Prop}
    (add : Raised H h e.f e.m e.X e.Y e.i e.j M U)
    (ag : Alt.Trace.Exterior (fun x => C x = true ↔ U x))
    (top : Alt.Trace.Exterior (fun x => max (H x) (h x) ≤ Alt.Trace.marked H bits x)) :
    Fits H bits e C := by
  obtain ⟨J,hJ⟩ := ag
  obtain ⟨K,hK⟩ := top
  refine ⟨J+K+1,fun x hx cx => ?_⟩
  have ux := (hJ x (by omega)).mp cx
  have ⟨a,b⟩ := add.inside _ ux
  refine ⟨a,b,(add.exact _ ux).1,?_⟩
  intro y adj out
  have := radius_adj adj.symm
  have uy := mt (hJ y (by omega)).mpr out
  exact Int.le_trans (add.edge _ ux _ adj uy) (hK y (by omega))

theorem PanelCheck.tangent (check : PanelCheck b p q xs H N e) (wall : e.wall = true)
    (per : Axial b p q) (stable : Stable b) (grad : GradientBound b G) (af0 : Affine p q O g)
    (hp : 0 < P) (hq : 0 < Q)
    (hu : Uniform ns P Q D (fun x => decide (H x ≤ e.f x+e.m)))
    (he : Uniform ns P Q D (fun x => decide (H x = e.f x+e.m)))
    (mx : e.X ∈ ns) (my : e.Y ∈ ns)
    (si : e.i.natAbs < D) (sj : e.j.natAbs < D) (lt : N < D)
    (mult : (P*Q)*(projection e.X e.X).natAbs ∣ W) (hw : 0 < W)
    (good : Good b H) (phys : Physical b h) (one : ∀ x, h x ≤ H x+1)
    (tails : Alt.Trace.Tails b g h) (fires : e.fires H h N) :
    ∃ (U : Site → Prop) (t : Table), Patch b xs H h U ∧ t ∈ wallTables ns W D ∧
      (∀ x, U x → e.i < projection e.X x ∧ e.j < projection e.Y x) ∧
      Alt.Trace.Exterior (fun x => (wallBit ns W D N e t x = true ↔ U x) ∧
        (Cone e.X e.Y N x → h x ≤ H x)) ∧
      ∀ bits, Alt.Trace.Exterior (fun x => max (H x) (h x) ≤ Alt.Trace.marked H bits x) →
        Fits H bits e (wallBit ns W D N e t) := by
  classical
  obtain ⟨z,d,R,M,L,data⟩ := check.wall wall per stable grad af0
  obtain ⟨J,sf⟩ := data.shift_bound
  have a := data.raise h good phys one fires
  have cone := data.shape.cone a check.1 data.pos data.jump sf phys one
  rw [data.norm] at mult
  have con := data.shape.consistent a check.1 hp hq hu he data.period data.zero data.cyl
    data.det data.orth data.high tails data.pos data.jump sf phys one mx my si sj
    (Nat.lt_of_le_of_lt data.depth_le lt) mult hw
  obtain ⟨B,hB,eB⟩ := con.fill
  obtain ⟨t,mem,read⟩ := Alt.Trace.bit_encode hw hw hB
  let U := Added H h e.f e.m e.X e.Y M
  have agree : Alt.Trace.Exterior (fun x => (wallBit ns W D N e t x = true ↔ U x) ∧
      (Cone e.X e.Y N x → h x ≤ H x)) := by
    apply (eB.both cone).imp
    rintro x ⟨bit,outer⟩
    have high (xhit : Cone e.X e.Y N x) : U x ∧ h x ≤ H x :=
      outer (cone_nested _ _ (R+d) N data.depth_le x xhit)
    refine ⟨?_,fun hx => (high hx).2⟩
    have e : (0 < atlasRead ns W W D t x) ↔ U x := by
      have := (read x).trans bit
      simpa only [decide_eq_decide] using this
    rw [wallBit_iff,e]
    exact ⟨fun h => h.elim (fun h => (high h).1) id,.inr⟩
  exact ⟨U,t,a.patch data.paid data.pins one,mem,a.inside,agree,
    fun _ upper => raised_fits a (agree.imp (fun _ hx => hx.1)) upper⟩

#print axioms Fits.local
#print axioms PanelCheck.tangent

end Arena.Pinned
