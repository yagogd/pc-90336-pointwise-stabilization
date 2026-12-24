import Arena.AltSeam

/-! A physical cylinder admits a finite prefix followed by a repeated
neighbourhood of nonpositive height increment. Shortening a witness with
least right endpoint gives an explicit length bound. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def colours (D : Nat) :=
  labelTables (2*(D*f.reach 0 f.width)) (fortSquare (f.reach 0 f.width))

def limit (D H : Nat) := H + 2*(f.colours D).length

def Ends (b : Field) (D H : Nat) (g : Signed) (j : Int) : Prop :=
  ∃ (h : Signed) (i c : Int), f.Patch b D H g h ∧ H ≤ i ∧ i < j ∧ c ≤ 0 ∧ f.Seam h i j c

variable {f} {h g : Signed} {b : Field} {D H : Nat}

theorem Patch.codes (u : f.Patch b D H g h) :
    ∃ v : Nat → Field, (∀ i, v i ∈ f.colours D) ∧
      ∀ i j, v i = v j →
        f.Seam h i j (h (f.tr O j) - h (f.tr O i)) := by
  let R := f.reach 0 f.width
  have sl (i : Nat) : SlopeBound (fun x => h (f.tr x i)) D :=
    fun _ _ he => u.slope _ _ (f.tr_adj he i)
  have ex (i : Nat) := table_signed (fun x => h (f.tr x i)) (h (f.tr O i)) (D*R) R
    (fun _ hx => bounded_diff (sl i) hx)
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice ex
  refine ⟨v,fun i => (hv i).1,?_⟩
  intro i j eq x hx
  have e (k : Nat) : (v k (f.slice x):Int) - ↑(D*R) = h (f.tr x k)-h (f.tr O k) := by
    have := (hv k).2 (f.slice x) (f.slice_radius hx)
    rw [f.slice_eq (f.tr_cyl u.cyl k) x] at this
    exact this
  have := e i
  rw [eq] at this
  have := e j
  omega

private theorem finite_repeat {I : Type} (l : List I) (v : Nat → I) (h : ∀ i, v i ∈ l) :
    ∃ i j, i < j ∧ j ≤ l.length ∧ v i = v j := by
  classical
  apply Classical.byContradiction
  intro no
  have unique : ((List.range (l.length+1)).map v).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact no ⟨i,j,lt,Nat.le_of_lt_succ (List.mem_range.mp hj),eq⟩
  have sub : (List.range (l.length+1)).map v ⊆ l := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h i
  have := unique.length_le_of_subset sub
  simp at this
  omega

theorem Patch.repeat_from (u : f.Patch b D H g h) (a : Int) (ha : 0 ≤ a) :
    ∃ i j c, a ≤ i ∧ i < j ∧ j ≤ a + (f.colours D).length ∧ f.Seam h i j c := by
  obtain ⟨v,hv,eq⟩ := u.codes
  obtain ⟨i,j,lt,le,e⟩ := finite_repeat (f.colours D) (fun n => v (a.toNat+n)) (fun _ => hv _)
  exact ⟨↑(a.toNat+i),↑(a.toNat+j),_,by omega,by omega,by omega,eq _ _ e⟩

theorem Patch.end_exists (u : f.Patch b D H g h) : ∃ j, f.Ends b D H g j := by
  obtain ⟨v,hv,eq⟩ := u.codes
  have inf : Often (fun i r : Nat => i = r ∧ H ≤ i) :=
    fun n => ⟨n+H,n+H,by omega,rfl,by omega⟩
  obtain ⟨a,ha⟩ := inf.select (f.colours D) v (fun i _ _ => hv i)
  obtain ⟨i,_,_,_,vi⟩ := ha H
  obtain ⟨M,hi⟩ := u.phys.2
  obtain ⟨k,vk,best⟩ := intMax (fun j => v j = a ∧ H ≤ j)
    (fun j => h (f.tr O j)) i ⟨vi,by omega⟩ M (fun _ _ => hi _)
  obtain ⟨j,r,hr,⟨jr,hj⟩,vj⟩ := ha (k+1)
  have := best j ⟨vj,hj⟩
  exact ⟨j,h,k,h (f.tr O j)-h (f.tr O k),u,by omega,by omega,by omega,
    eq k j (vk.1.trans vj.symm)⟩

theorem BandD.short (hg : f.BandD b D g) (per : Axial b f.p f.q) (H : Nat) :
    ∃ n : Int, n ≤ (f.limit D H : Int) ∧ f.Ends b D H g n := by
  obtain ⟨_,u⟩ := hg.patch H
  obtain ⟨j,hj⟩ := u.end_exists
  obtain ⟨n,hn,short⟩ := min_at (f.Ends b D H g) Int.toNat j hj
  refine ⟨n,?_,hn⟩
  obtain ⟨h,a,d,v,ha,lt,hd,last⟩ := hn
  have pre : a ≤ H + ((f.colours D).length:Int) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,j,c,hi,hij,hj,e⟩ := v.repeat_from H (by omega)
    have := short (n-(j-i)) ⟨_,a-(j-i),d,e.preserve per v hi,by omega,by omega,hd,
      e.before last (by omega) lt⟩
    omega
  have post : n ≤ a + (f.colours D).length := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,j,c,hi,hij,hj,e⟩ := v.repeat_from a (by omega)
    by_cases nonpos : c ≤ 0
    · have := short j ⟨h,i,c,v,by omega,hij,nonpos,e⟩
      omega
    have := short (n-(j-i)) ⟨_,a,d-c,e.preserve per v (by omega),ha,by omega,by omega,
      e.inside last hi (by omega)⟩
    omega
  unfold limit; omega

end Arena.Alt.Face
