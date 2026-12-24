import Arena.FiniteAtlas

/-! Any local predicate determined by residues and clipped projections
can be checked on a finite square. Translation by a fixed offset only
requires a larger clipping depth. -/

namespace Arena.Finite

open Alt

def Uniform {α : Type} (ns : List Site) (p q D : Nat) (f : Site → α) : Prop :=
  ∀ x y, Same ns p q D x y → f x = f y

variable {α β γ : Type} {ns ms : List Site} {p q P Q D M : Nat}
  {f : Site → α} {g : Site → β} {x y Y : Site} {r : Int}

theorem Uniform.enlarge (h : Uniform ns p q D f)
    (sub : ns ⊆ ms) (le : D ≤ M) : Uniform ms p q M f :=
  fun x y eq => h x y (eq.weaken sub le)

theorem Uniform.period (h : Uniform ns p q D f)
    (hP : 0 < P) (hQ : 0 < Q) (dp : p ∣ P) (dq : q ∣ Q) : Uniform ns P Q D f :=
  fun x y eq => h x y (eq.divide hP hQ dp dq)

theorem Uniform.translate (h : Uniform ns p q D f) (hp : 0 < p) (hq : 0 < q)
    (z : Site) : Uniform ns p q (D + atlasSize ns * radius z) (fun x => f (shift x z)) :=
  fun _ _ eq => h _ _ (eq.translate hp hq z (Nat.le_refl _))

theorem Uniform.map (h : Uniform ns p q D f) (op : α → γ) :
    Uniform ns p q D (fun x => op (f x)) :=
  fun x y eq => congrArg op (h x y eq)

theorem Uniform.combine (hf : Uniform ns p q D f) (hg : Uniform ns p q D g)
    (op : α → β → γ) : Uniform ns p q D (fun x => op (f x) (g x)) :=
  fun x y eq => by dsimp only; rw [hf x y eq,hg x y eq]

theorem uniform_constant (ns : List Site) (p q D : Nat) (a : α) :
    Uniform ns p q D (fun _ => a) := fun _ _ _ => rfl

theorem uniform_periodic {b : Field} (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (ns : List Site) (D : Nat) : Uniform ns p q D b :=
  fun _ _ eq => eq.background hp hq per

theorem uniform_read (ns : List Site) (p q D : Nat) (t : List (Site × Nat)) :
    Uniform ns p q D (atlasRead ns p q D t) := atlasRead_atlas ns p q D t

theorem uniform_clip (h : Same ns p q D x y) (mem : Y ∈ ns) (small : r.natAbs < D) :
    (r ≤ projection Y x ↔ r ≤ projection Y y) ∧
    (projection Y x ≤ r ↔ projection Y y ≤ r) := by
  have cmp := h.2.2 Y mem
  unfold clip at cmp
  omega

theorem uniform_strip (h : Same ns p q D x y) (mem : Y ∈ ns) (small : M < D) :
    (projection Y x).natAbs ≤ M ↔ (projection Y y).natAbs ≤ M := by
  have cmp := h.2.2 Y mem
  unfold clip at cmp
  omega

theorem uniform_test {test : Site → Bool} (h : Uniform ns p q D test)
    (hp : 0 < p) (hq : 0 < q) :
    atlasAll ns p q D test = true ↔ ∀ x, test x = true :=
  atlasAll_iff hp hq h

end Arena.Finite
