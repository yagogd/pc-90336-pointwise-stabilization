import Arena.AltPotential
import Arena.FortSearch

/-! A bounded field with sector and strip tails can be encoded by a table
of residues and finitely many clipped integral projections. -/
namespace Arena.Alt

def Same (ns : List Site) (P Q D : Nat) (x y : Site) : Prop :=
  residue x.1 P = residue y.1 P ∧ residue x.2 Q = residue y.2 Q ∧
  ∀ n ∈ ns, clip D (projection n x) = clip D (projection n y)

def Atlas (ns : List Site) (P Q D : Nat) (v : Field) : Prop :=
  ∀ x y, Same ns P Q D x y → v x = v y

def atlasSize (ns : List Site) := (ns.map radius).sum + 1
def atlasSpan (ns : List Site) (P Q D : Nat) :=
  D + atlasSize ns * (P*Q*atlasSize ns)
def atlasBound (ns : List Site) (P Q D : Nat) :=
  (atlasSize ns + atlasSize ns) * atlasSpan ns P Q D

variable {ns : List Site} {P Q D : Nat} {x y z : Site}

theorem Same.refl (ns : List Site) (P Q D : Nat) (x : Site) : Same ns P Q D x x :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Same.symm (h : Same ns P Q D x y) : Same ns P Q D y x :=
  ⟨h.1.symm,h.2.1.symm,fun n i => (h.2.2 n i).symm⟩

theorem Same.trans (h : Same ns P Q D x y) (k : Same ns P Q D y z) : Same ns P Q D x z :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,fun n i => (h.2.2 n i).trans (k.2.2 n i)⟩

theorem clip_small {a b : Int} (e : clip D a = clip D b) (h : a.natAbs < D) : a = b := by
  unfold clip at e
  omega

theorem clip_down {d : Nat} (h : d ≤ D) {a b : Int} (e : clip D a = clip D b) :
    clip d a = clip d b := by
  unfold clip at *
  omega

theorem Same.weaken {ms : List Site} {d : Nat} (h : Same ns P Q D x y) (sub : ms ⊆ ns)
    (le : d ≤ D) : Same ms P Q d x y :=
  ⟨h.1,h.2.1,fun n i => clip_down le (h.2.2 n (sub i))⟩

theorem atlasSize_pos (ns : List Site) : 0 < atlasSize ns := Nat.succ_pos _

theorem atlasSize_le {n : Site} (h : n ∈ ns) : radius n ≤ atlasSize ns := by
  induction ns with
  | nil => simp at h
  | cons m ns ih =>
    simp only [List.mem_cons] at h
    simp only [atlasSize,List.map_cons,List.sum_cons]
    rcases h with rfl|h
    · omega
    · have := ih h
      unfold atlasSize at this
      omega

end Arena.Alt
