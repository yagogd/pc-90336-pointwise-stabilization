import Arena.AltTraceTest
import Arena.AltTraceMaskPR

namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {f : α → Face} {b : α → Field}
  {ns V : α → List Site} {rs : α → Rays} {P Q D A d B : α → Nat}
  {H : α → Signed} {base bits : α → Region}

theorem matchTest_pr (hf : Face.GeometryPR f) (hb : Primrec₂ b) (hd : Primrec d)
    (hB : Primrec B) (hn : Primrec ns) (hv : Primrec V) (hp : Primrec P)
    (hq : Primrec Q) (hD : Primrec D) (ha : Primrec A) (hr : Primrec rs)
    (hH : Primrec₂ H) (hbase : Primrec₂ base) (hbits : Primrec₂ bits) :
    Primrec (fun z => matchTest (f z) (b z) (d z) (B z) (ns z) (V z)
      (P z) (Q z) (D z) (A z) (rs z) (H z) (base z) (bits z)) :=
  Face.windowMatch_pr hf hb hd hB (period_pr hp hq hr)
    (maskTrace_pr hn hv hp hq hD ha hr hH hbase (hf.lattice_pr hf.ht))
    (maskTrace_pr hn hv hp hq hD ha hr hH hbits (hf.lattice_pr hf.ht))

#print axioms matchTest_pr
end Arena.Alt.Trace
