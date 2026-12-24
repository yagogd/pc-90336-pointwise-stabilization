import Arena.FinitePanel
import Arena.FinitePumpEffective

/-! A bounded route is recorded by its endpoint and all sites it
visits, relative to its start. The compiler quantifies over the input-
dependent list of these offset records, keeping the start symbolic. -/

namespace Arena.Finite.Paths

open Arena.Pinned

abbrev PathCode := Site × List Site

def stay : PathCode := (O,[O])

def step (d : Site) (r : PathCode) : PathCode :=
  (shift d r.1, O :: r.2.map (shift d))

def advance (rs : List PathCode) : List PathCode :=
  stay :: fourMoves.flatMap (fun d => rs.map (step d))

def paths : Nat → List PathCode
  | 0 => [stay]
  | n+1 => advance (paths n)

theorem stay_mem (n : Nat) : stay ∈ paths n := by
  cases n <;> exact .head _

theorem step_mem {n : Nat} {d : Site} {r : PathCode} (hd : d ∈ fourMoves)
    (hr : r ∈ paths n) : step d r ∈ paths (n+1) :=
  .tail _ (List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨r,hr,rfl⟩⟩)

theorem move_iff (x y : Site) : Adj x y ↔ ∃ d ∈ fourMoves, y = shift x d := by
  simp [fourMoves,Adj,shift,E,N,W,S,O,Int.sub_eq_add_neg]

variable {P : Site → Prop} {T : Site → Site → Prop} {n : Nat} {x y : Site}

def Allowed (P : Site → Prop) (x : Site) (r : PathCode) :=
  ∀ d ∈ r.2, P (shift x d)

theorem stay_iff : Allowed P x stay ↔ P x := by simp [Allowed,stay,shift_O]

theorem step_iff (d : Site) (r : PathCode) :
    Allowed P x (step d r) ↔ P x ∧ Allowed P (shift x d) r := by
  simp only [Allowed,step,List.forall_mem_cons,List.forall_mem_map,shift_O,shift_assoc]

theorem route_iff :
    Route P n x y ↔ ∃ r ∈ paths n, y = shift x r.1 ∧ Allowed P x r := by
  constructor
  · intro w
    induction w with
    | here h => exact ⟨_,stay_mem _,(shift_O _).symm,stay_iff.mpr h⟩
    | @step n x u y hx adj _ ih =>
      obtain ⟨d,hd,rfl⟩ := (move_iff x u).mp adj
      obtain ⟨r,hr,eq,ok⟩ := ih
      exact ⟨_,step_mem hd hr,eq.trans (shift_assoc ..),(step_iff ..).mpr ⟨hx,ok⟩⟩
  · rintro ⟨r,hr,rfl,ok⟩
    induction n generalizing x r with
    | zero =>
      obtain rfl := List.mem_singleton.mp hr
      rw [show stay.1 = O by rfl,shift_O]
      exact .here (stay_iff.mp ok)
    | succ n ih =>
      rcases List.mem_cons.mp hr with rfl|hs
      · rw [show stay.1 = O by rfl,shift_O]
        exact .here (stay_iff.mp ok)
      obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hs
      obtain ⟨r,sm,rfl⟩ := List.mem_map.mp mem
      obtain ⟨px,visits⟩ := (step_iff d r).mp ok
      change Route P (n+1) x (shift x (shift d r.1))
      rw [← shift_assoc]
      exact .step px ((move_iff ..).mpr ⟨_,hd,rfl⟩) (ih r sm visits)

theorem finds_iff :
    Finds P T n x ↔ ∃ r ∈ paths n, Allowed P x r ∧ T x (shift x r.1) := by
  constructor
  · rintro ⟨y,path,target⟩
    obtain ⟨r,hr,rfl,ok⟩ := route_iff.mp path
    exact ⟨r,hr,ok,target⟩
  · rintro ⟨r,hr,ok,target⟩
    exact ⟨_,route_iff.mpr ⟨r,hr,rfl,ok⟩,target⟩

theorem step_pr : Primrec₂ step := by
  unfold Primrec₂ step
  apply Primrec.pair (shift_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  apply Primrec.list_cons.comp (Primrec.const O)
  apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
  exact shift_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

theorem advance_pr : Primrec advance := by
  unfold advance
  apply Primrec.list_cons.comp (Primrec.const stay)
  apply Primrec.list_flatMap (Primrec.const fourMoves)
  apply Primrec.list_map Primrec.fst
  exact step_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem paths_pr : Primrec paths := by
  have step' : Primrec₂ (fun (_ : Nat) (rs : List PathCode) => advance rs) :=
    advance_pr.comp Primrec.snd
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [stay]) step').of_eq ?_
  intro n
  change advance^[n] [stay] = paths n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,paths]

end Arena.Finite.Paths

namespace Arena.Presburger

open Arena.Pinned Arena.Finite.Paths

variable {α : Type} [Primcodable α] {x : α → Env → Site} {n : α → Nat}
  {P : α → Site → Prop} {T : α → Site → Site → Prop}

theorem Place.finds (hx : Place x) (hp : Zone P) (hn : Primrec n)
    (ht : Rel (fun z : α × Site => fun ρ =>
      T z.1 (x z.1 ρ) (Arena.shift (x z.1 ρ) z.2))) :
    Rel (fun z ρ => Finds (P z) (T z) (n z) (x z ρ)) := by
  have pt : Zone (fun z : (α × PathCode) × Site => P z.1.1) :=
    hp.comp (Primrec.fst.comp Primrec.fst)
  have contained : Rel (fun z : α × PathCode => fun ρ =>
      Allowed (P z.1) (x z.1 ρ) z.2) := by
    have root : Primrec (fun z : (α × PathCode) × Site => z.1.1) := Primrec.fst.comp Primrec.fst
    exact (((hx.comp root).shift (Place.param Primrec.snd)).test pt).listAll
      (Primrec.snd.comp Primrec.snd)
  have target : Rel (fun z : α × PathCode => fun ρ =>
      T z.1 (x z.1 ρ) (Arena.shift (x z.1 ρ) z.2.1)) :=
    ht.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  exact ((contained.and target).listAny (paths_pr.comp hn)).congr (fun z ρ =>
    (finds_iff (P:=P z) (T:=T z) (n:=n z) (x:=x z ρ)).symm)

end Arena.Presburger
