import Arena.FiniteMask

/-! A prescribed terminal pattern B may lose finitely many of its sites.
Additions outside B are allowed only on E, and must have finite support.
A single local obligation in B can ask for arbitrarily many such additions,
but all their own inequalities must be paid in the same witness. -/

namespace Arena.Exterior
open Arena.Point

abbrev Set := Site → Prop

def Admissible (A B E T : Set) : Prop :=
  (∀ x, T x → ¬ A x ∧ (B x ∨ E x)) ∧
  ∃ R : Nat, ∀ x, R < radius x → T x → B x

def Eventual (B T : Set) : Prop :=
  ∃ R : Nat, ∀ x, R < radius x → (T x ↔ B x)

def Change (c : Signed) (A B E : Set) : Prop :=
  ∃ T : Set, (∃ x, T x) ∧ Admissible A B E T ∧ Eventual B T ∧
    ∀ x, T x → SQuota c T x

def Supply (c : Signed) (A B E : Set) (P : List Site) (x : Site) : Prop :=
  ∃ T : Set, T x ∧ Admissible A B E T ∧ (∀ y, T y → y ∉ P) ∧
    ∀ y, T y → (y = x ∨ ¬ B y) → SQuota c T y

def Run (c : Signed) (A B E : Set) : List Site → Prop
  | [] => True
  | x :: L => Run c A B E L ∧ B x ∧ ¬ Supply c A B E L x

def Burn (c : Signed) (A B E : Set) (x : Site) : Prop :=
  ∃ L, Run c A B E L ∧ x ∈ L

variable {c : Signed} {A B E T : Set} {P Q L : List Site} {x y : Site}

theorem Supply.mono (h : Supply c A B E P x) (le : Q ⊆ P) : Supply c A B E Q x := by
  obtain ⟨T,tx,legal,no,quota⟩ := h
  exact ⟨T,tx,legal,fun z hz e => no _ hz (le e),quota⟩

theorem Run.append (p : Run c A B E P) (q : Run c A B E Q) : Run c A B E (P++Q) := by
  induction P with
  | nil => exact q
  | cons x P ih =>
    rw [Run] at p
    rw [List.cons_append,Run]
    exact ⟨ih p.1,p.2.1,fun h => p.2.2 (h.mono (fun _ e => List.mem_append.mpr (.inl e)))⟩

theorem Run.in_base (p : Run c A B E P) (mem : x ∈ P) : B x := by
  induction P with
  | nil => cases mem
  | cons y P ih =>
    rw [Run] at p
    rcases List.mem_cons.mp mem with rfl|e
    · exact p.2.1
    · exact ih p.1 e

theorem Burn.base (hx : Burn c A B E x) : B x := by
  obtain ⟨P,p,e⟩ := hx
  exact p.in_base e

theorem Burn.cover (h : ∀ x ∈ P, Burn c A B E x) : ∃ L, Run c A B E L ∧ P ⊆ L := by
  induction P with
  | nil => exact ⟨[],trivial,fun _ e => e⟩
  | cons x P ih =>
    obtain ⟨Q,q,e⟩ := h x (List.mem_cons_self ..)
    obtain ⟨L,l,sub⟩ := ih (fun z hz => h z (.tail _ hz))
    refine ⟨Q++L,q.append l,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact List.mem_append.mpr (.inl e)
    · exact List.mem_append.mpr (.inr (sub hz))

theorem Burn.step (p : ∀ z ∈ P, Burn c A B E z) (bx : B x)
    (no : ¬ Supply c A B E P x) : Burn c A B E x := by
  obtain ⟨L,run,le⟩ := cover p
  exact ⟨x :: L,by rw [Run]; exact ⟨run,bx,fun h => no (h.mono le)⟩,List.mem_cons_self ..⟩

theorem Burn.out (p : ∀ z ∈ P, Burn c A B E z) (bx : B x) (un : ¬ Burn c A B E x) :
    Supply c A B E P x :=
  Classical.byContradiction (fun h => un (Burn.step p bx h))

theorem Run.avoid (run : Run c A B E P) (leg : Admissible A B E T)
    (pay : ∀ z, T z → (z ∈ P ∨ ¬ B z) → SQuota c T z) : ∀ z, T z → z ∉ P := by
  induction P with
  | nil => exact fun _ _ e => nomatch e
  | cons x P ih =>
    rw [Run] at run
    have old := ih run.1 (fun z tz e => pay z tz (e.imp_left (List.Mem.tail _)))
    intro z tz hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact run.2.2 ⟨T,tz,leg,old,fun y ty e => pay y ty (e.imp_left fun a =>
        List.mem_cons.mpr (.inl a))⟩
    · exact old _ tz hz

theorem Burn.avoid (leg : Admissible A B E T)
    (pay : ∀ z, T z → (Burn c A B E z ∨ ¬ B z) → SQuota c T z) (tx : T x) :
    ¬ Burn c A B E x := by
  rintro ⟨P,p,e⟩
  exact p.avoid leg (fun z tz h => pay z tz (h.imp_left fun a => ⟨P,p,a⟩)) x tx e

end Arena.Exterior
