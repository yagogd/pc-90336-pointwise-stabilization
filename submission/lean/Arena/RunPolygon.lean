import Arena.RunSetup
import Arena.RunInner
import Arena.FinitePolygonEffective

/-! No oracle is required to evaluate a proposed polygon certificate.
The following function contains all the executable geometric tests. -/
namespace Arena.Runtime
open Arena.Finite

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

def polygon (z : Probe) (w : PolygonNoCode) : Bool :=
  let b := background z.1.1
  let p := width z.1.1
  let q := height z.1.1
  let xs := z.1.2
  let a := lookup z.2
  let V := w.1.1.1.1
  let t := w.1.1.1.2
  let N := w.1.1.2.1
  let cs := w.1.1.2.2.1
  let A := w.1.1.2.2.2
  let ns := w.1.2.1.1
  let P := w.1.2.1.2.1+1
  let Q := w.1.2.1.2.2.1+1
  let D := w.1.2.1.2.2.2
  let es := w.1.2.2.1
  let ms := w.1.2.2.2.1
  let r := w.1.2.2.2.2.1
  let B := w.1.2.2.2.2.2
  setupTest b (p:=p) (q:=q) (Nat.succ_pos _) (Nat.succ_pos _)
    xs a V (p*q) t N cs A ns P Q D es ms r w.2.1 &&
    (gateTest b p q cs es w.2.2.1 &&
      innerTest b p q xs a V (p*q) t N cs A ns P Q D es ms r B w.2.2.2)

theorem polygon_eq (z : Probe) (w : PolygonNoCode) :
    polygon z w = polygonNoTest z w := by
  have hp : 0 < width z.1.1 := Nat.succ_pos _
  have hq : 0 < height z.1.1 := Nat.succ_pos _
  simp only [polygon,polygonNoTest,polygonReject,setupTest_eq (background z.1.1) hp hq,innerTest_eq hp hq]

theorem polygon_primrec : Primrec₂ polygon :=
  polygonNoTest_pr.of_eq (fun z w => (polygon_eq z w).symm)

#print axioms polygon_eq
#print axioms polygon_primrec
end Arena.Runtime
