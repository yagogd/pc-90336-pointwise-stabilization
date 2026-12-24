import Arena.FinitePresburgerQuant

/-! Binding the output of a Presburger-definable function as an additional
integer variable. Renaming is not required to be injective. -/

namespace Arena.Presburger

variable {α β : Type} [Primcodable α] [Primcodable β]

def renameForm (g : Nat → Nat) (f : Form) : Form :=
  (f.1,f.2.map fun t => (g t.1,t.2))

def renameLit (g : Nat → Nat) (l : Lit) : Lit :=
  (l.1,l.2.1,renameForm g l.2.2)

def renameFormula (g : Nat → Nat) (s : Formula) : Formula :=
  s.map fun c => c.map (renameLit g)

theorem value_rename (g : Nat → Nat) (f : Form) (ρ : Env) :
    value (renameForm g f) ρ = value f (fun i => ρ (g i)) := by
  suffices hs : ∀ ts : Linear.Terms,
      Linear.sumTerms (ts.map fun t => (g t.1,t.2)) ρ =
      Linear.sumTerms ts (fun i => ρ (g i)) by
    simp only [value, Linear.val, renameForm, hs]
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.2 * ρ (g t.1) + Linear.sumTerms (ts.map fun t => (g t.1,t.2)) ρ =
      t.2 * ρ (g t.1) + Linear.sumTerms ts (fun i => ρ (g i))
    rw [ih]

theorem holds_rename (g : Nat → Nat) (l : Lit) (ρ : Env) :
    Holds (renameLit g l) ρ ↔ Holds l (fun i => ρ (g i)) := by
  simp only [Holds,renameLit,value_rename]

theorem sat_rename (g : Nat → Nat) (s : Formula) (ρ : Env) :
    Sat (renameFormula g s) ρ ↔ Sat s (fun i => ρ (g i)) := by
  simp only [Sat,renameFormula,Valid,List.mem_map]
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,ok⟩
    exact ⟨c,hc,fun l hl => (holds_rename _ _ _).mp (ok _ (List.mem_map.mpr ⟨l,hl,rfl⟩))⟩
  · rintro ⟨c,hc,ok⟩
    refine ⟨_,⟨c,hc,rfl⟩,?_⟩
    intro k hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    exact (holds_rename _ _ _).mpr (ok _ hl)

variable {g : Nat → Nat} {e f : α → Env → Int} {P : α → Env → Prop}

theorem renameForm_pr (hg : Primrec g) : Primrec (renameForm g) := by
  unfold renameForm
  apply Primrec.pair Primrec.fst
  apply Primrec.list_map Primrec.snd
  exact (hg.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)

theorem renameFormula_pr (hg : Primrec g) : Primrec (renameFormula g) := by
  have hl : Primrec (renameLit g) := Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((renameForm_pr hg).comp (Primrec.snd.comp Primrec.snd)))
  unfold renameFormula
  apply Primrec.list_map Primrec.id
  apply Primrec.list_map Primrec.snd
  exact hl.comp Primrec.snd

theorem Rel.rename (hp : Rel P) (hg : Primrec g) :
    Rel (fun z ρ => P z (fun i => ρ (g i))) := by
  obtain ⟨s,hs,eq⟩ := hp
  exact ⟨_,(renameFormula_pr hg).comp hs,fun z ρ => (sat_rename ..).trans (eq z _)⟩

theorem Expr.rename (he : Expr e) (hg : Primrec g) :
    Expr (fun z ρ => e z (fun i => ρ (g i))) := by
  obtain ⟨u,hu,eq⟩ := he
  exact ⟨_,(renameForm_pr hg).comp hu,fun z ρ => (value_rename ..).trans (eq z _)⟩

def tail (ρ : Env) : Env := fun i => ρ (i+1)
def push (ρ : Env) (x : Int) : Env := put (fun i => ρ i.pred) 0 x

@[simp] theorem tail_push (ρ : Env) (x : Int) : tail (push ρ x) = ρ := by
  funext i
  simp [tail,push,put]

@[simp] theorem push_head (ρ : Env) (x : Int) : push ρ x 0 = x := put_here

theorem Rel.tail (hp : Rel P) : Rel (fun z ρ => P z (tail ρ)) :=
  hp.rename Primrec.succ

theorem Rel.existsHead (hp : Rel P) : Rel (fun z ρ => ∃ a, P z (push ρ a)) :=
  (hp.existsAt 0).rename Primrec.pred

theorem Rel.forallHead (hp : Rel P) : Rel (fun z ρ => ∀ a, P z (push ρ a)) :=
  (hp.forallAt 0).rename Primrec.pred

/-- The extra slot at index zero contains the value of the term. -/
def Term (e : α → Env → Int) : Prop := Rel (fun z ρ => e z (tail ρ) = ρ 0)

theorem Term.graph (he : Term e) : Rel (fun z ρ => e z (tail ρ) = ρ 0) := he

theorem Expr.term (he : Expr e) : Term e :=
  (he.rename Primrec.succ).eq (Expr.atIndex 0)

theorem Term.comp {a : β → α} (he : Term e) (ha : Primrec a) :
    Term (fun z ρ => e (a z) ρ) := he.graph.comp ha

theorem Term.congr (he : Term e) (eq : ∀ z ρ, e z ρ = f z ρ) : Term f :=
  he.graph.congr (fun z ρ => by rw [eq])

theorem Term.rename (he : Term e) (hg : Primrec g) :
    Term (fun z ρ => e z (fun i => ρ (g i))) := by
  let k := fun i : Nat => if i = 0 then 0 else g i.pred + 1
  have hk : Primrec k := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 0) (Primrec.succ.comp (hg.comp Primrec.pred))
  refine (he.graph.rename hk).congr ?_
  intro z ρ
  have eq : tail (fun i => ρ (k i)) = fun i => tail ρ (g i) := by
    funext i
    simp [tail,k]
  rw [eq]
  rfl

theorem Term.tail (he : Term e) : Term (fun z ρ => e z (tail ρ)) :=
  he.rename Primrec.succ

theorem Term.bind (he : Term e) {R : α → Env → Int → Prop}
    (hr : Rel (fun z ρ => R z (Presburger.tail ρ) (ρ 0))) : Rel (fun z ρ => R z ρ (e z ρ)) :=
  (he.graph.and hr).existsHead.congr (fun _ _ => by simp)

end Arena.Presburger
