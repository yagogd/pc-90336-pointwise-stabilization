import Arena.PointCatalog
import Arena.FiniteExterior
import Arena.FiniteFinal

/-! The inner quantifiers of the finite rejection certificate. Each
selection of tangent and plain sectors is paired with all ray masks. -/
namespace Arena.Pinned

open Arena.Finite Arena.Alt

def wallPeriod (P Q : Nat) (L : List Panel) := Alt.Trace.period P Q (L.map Panel.pair)

def options (ns : List Site) (P Q D : Nat) (L : List Panel) : List Selection :=
  catalog L ([] :: wallTables ns (wallPeriod P Q L) D)

def trial (p q : Nat) (cs : List Alt.Trace.RayCode) (A : Nat) (ns : List Site)
    (P Q D : Nat) (H : Signed) (l : Selection) (t : Table) : Region :=
  Alt.Trace.mask ns P Q D A (Alt.Trace.rays p q cs) (Alt.Trace.base H (plainList l)) t

def Inner (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (L : List Panel) (ms : List Site) (r B : Nat) : Prop :=
  let H := shapeRead V k t
  let rs := Alt.Trace.rays p q cs
  let W := wallPeriod P Q L
  let U := W * Alt.Trace.period P Q rs
  ∀ l ∈ options ns P Q D L, ∀ w ∈ Alt.Trace.maskTables ns P Q D A rs,
    let bits := trial p q cs A ns P Q D H l w
    Alt.Trace.tryMatch b p q cs B ns V P Q D A H (Alt.Trace.base H (plainList l)) bits = true →
    (∀ z ∈ walls l, Fits H bits z.1 (wallBit ns W D N z.1 z.2)) →
    ∃ code, finalTest b p q xs a V k t (Alt.Trace.names ns rs) U U (Alt.Trace.depth D A)
      (totalBits ns W D N bits l) ms r code = true

variable {b a : Field} {p q P Q D k N A r : Nat} {xs : Table} {ns V ms : List Site}
  {H : Signed} {L : List Panel} {l : Selection} {z : Panel × Table}
  {cs : List Alt.Trace.RayCode}

theorem option_mem (mem : l ∈ options ns P Q D L) (m : z ∈ l) : z.1 ∈ L :=
  (catalog_mem mem (show (z.1,z.2) ∈ l from m)).1

theorem plainList_subset (mem : l ∈ options ns P Q D L) : plainList l ⊆ L := by
  intro e m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact option_mem mem (List.mem_filter.mp mz).1

theorem wallPeriod_pos (hp : 0 < P) (hq : 0 < Q) (L : List Panel) :
    0 < wallPeriod P Q L := Alt.Trace.period_pos hp hq _

theorem wallPeriod_dvd {e : Panel} (mem : e ∈ L) (nx : e.X ≠ O) (P Q : Nat) :
    P*Q*(projection e.X e.X).natAbs ∣ wallPeriod P Q L :=
  Alt.Trace.period_ray (Y:=e.Y) (List.mem_map.mpr ⟨e,mem,rfl⟩) nx P Q

theorem inner_pos (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r) :
    0 < wallPeriod P Q L * Alt.Trace.period P Q (Alt.Trace.rays p q cs) :=
  Nat.mul_pos (wallPeriod_pos setup.align.1 setup.align.2.1 _)
    (Alt.Trace.period_pos setup.align.1 setup.align.2.1 _)

theorem inner_uniform (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (mem : l ∈ options ns P Q D L) (w : Table) :
    let rs := Alt.Trace.rays p q cs
    let W := wallPeriod P Q L
    let U := W * Alt.Trace.period P Q rs
    Uniform (Alt.Trace.names ns rs) U U (Alt.Trace.depth D A)
      (totalBits ns W D N (trial p q cs A ns P Q D H l w) l) := by
  have pos := inner_pos setup
  intro rs W U
  have base := (setup.align.subset (plainList_subset mem)).uniform
  have prof := Alt.Trace.mask_profile setup.align.1 setup.align.2.1 base A rs w
  have hb : Uniform (Alt.Trace.names ns rs) U U (Alt.Trace.depth D A)
      (trial p q cs A ns P Q D H l w) :=
    Uniform.period prof pos pos (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  have each (z : Panel × Table) (hz : z ∈ walls l) :
      Uniform (Alt.Trace.names ns rs) U U (Alt.Trace.depth D A) (wallBit ns W D N z.1 z.2) := by
    obtain ⟨mx,my,_⟩ := setup.align.2.2.2.2 _ (option_mem mem (List.mem_filter.mp hz).1)
    have u := wallBit_uniform (W:=W) z.1 z.2 setup.align.2.2.1 mx my
    exact (u.period pos pos (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)).enlarge
      (List.subset_append_left _ _) (by unfold Alt.Trace.depth; omega)
  intro x y he
  apply Bool.eq_iff_iff.mpr
  rw [totalBits_iff,totalBits_iff,hb x y he]
  exact or_congr Iff.rfl (exists_congr fun z =>
    and_congr_right (fun hz => by rw [each z hz x y he]))

#print axioms inner_uniform
end Arena.Pinned
