import Arena.PointStripCert

/-!
Only the physical competitor is assumed to be admissible. Neither
realizability nor admissibility is required of a negative witness.
-/
namespace Arena.Point

open Arena.Slope

variable {b a : Field} {c g h : Signed} {A T : Site → Prop}
    {X Y n : Site} {p q r k : Nat} {xs : List (Site × Nat)} {V : List Site}

theorem stripCap_neg (p q r : Nat) (Y : Site) :
    stripCap p q r (neg Y) = stripCap p q r Y := by
  simp only [stripCap,armBudget,negative_radius]

theorem EndTest.confine (e : EndTest c V X Y p q r b)
    (hp : 0 < p) (hq : 0 < q) (det : determinant X Y ≠ 0)
    (shot : Shoots c A Y) (seed : ∀ x, A x → projection Y x ≤ (r:Int))
    (avoid : ∀ x, T x → ¬ A x) (quota : ∀ x, T x → SQuota c T x)
    (bound : ∀ n ∈ V, Capped T n) :
    ∀ x, T x → projection Y x ≤ (stripCap p q r Y : Int) := by
  have stable (x : Site) (hx : (r:Int) < projection Y x) : c x ≤ 3 := by
    rw [e.tail x (Int.le_of_lt hx)]
    have := e.stable x
    omega
  have exit := shot.escape r seed stable T avoid quota
  have local' (x : Site) (hx : T x) (hi : (r:Int) + radius Y ≤ projection Y x) : Quota b T x := by
    have := quota x hx
    rw [SQuota,e.tail x (by omega)] at this
    unfold Quota
    omega
  intro x hx
  apply Int.le_of_not_gt
  intro high
  have deep : (r:Int) + 1 + armBudget p q Y ≤ projection Y x := by
    unfold stripCap at high
    omega
  rcases e.check with pol|⟨⟨a,pos,ha⟩,no,no'⟩
  · exact pol.exclusion hp hq e.stable e.per det local' exit (Int.le_refl _) deep hx
  have cap : Capped T Y := by
    obtain ⟨B,hB⟩ := bound _ ha
    refine ⟨max 0 B,?_⟩
    intro z hz
    have le := hB z hz
    change dot (times _ _) _ ≤ _ at le
    rw [dot_symm,dot_times,dot_symm] at le
    change (a:Int)*projection Y z ≤ _ at le
    by_cases small : projection Y z ≤ 0
    · omega
    have h := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ a by omega)
      (show 0 ≤ projection Y z by omega)
    rw [Int.one_mul] at h
    omega
  exact side_exclusion e.per hp hq det no no' local' cap exit (Int.le_refl _) deep hx

theorem StripReady.empty (cert : StripReady c A V)
    (avoid : ∀ x, T x → ¬ A x) (quota : ∀ x, T x → SQuota c T x)
    (bound : ∀ n ∈ V, Capped T n) : ∀ x, ¬ T x := by
  obtain ⟨X,Y,p,q,r,b₁,b₂,hp,hq,det,seed,t₁,t₂,shot,shot',R,v,w,P,Q,cover⟩ := cert
  have top := t₁.confine hp hq det shot (fun x hx => by have := seed x hx; omega) avoid quota bound
  have bottom := t₂.confine hp hq (det_swap (neg_swap (det_swap det))) shot'
    (fun x hx => by
      rw [projection_neg]
      rcases hx with hx|hx
      · have := seed x hx; omega
      · omega)
    (fun x tx hx => by
      rcases hx with hx|hx
      · exact avoid x tx hx
      · have := top x tx; omega)
    quota bound
  apply cover.empty avoid quota
  intro x hx
  have := top x hx
  have := bottom x hx
  rw [projection_neg,stripCap_neg] at this
  omega

theorem signed_contact (good : Good b g) (m : Int) (le : ∀ x, g x - h x ≤ m) :
    ∀ x, g x - h x = m → SQuota (res b h) (fun y => g y - h y = m) x := by
  intro x eq
  have pay (y : Site) : g y + (off (fun y => g y - h y = m) y : Int) ≤ h y + m := by
    have := le y
    by_cases same : g y - h y = m
    · simp [off,same]; omega
    · simp [off,same]; omega
  have := pay (E x)
  have := pay (W x)
  have := pay (N x)
  have := pay (S x)
  have ok := good x
  unfold At at ok
  unfold SQuota res incoming
  omega

theorem shape_cap (shape : Finite.Shape V k h) (cap : ∃ L : Int, ∀ x, T x → h x ≤ L) :
    ∀ n ∈ V, Capped T n := by
  obtain ⟨B,hB⟩ := shape.bounded
  obtain ⟨_,_,_,_,hk,_⟩ := shape
  obtain ⟨L,hl⟩ := cap
  intro n hn
  refine ⟨(L+B+1)*k,?_⟩
  intro x hx
  have := hB x
  have := hl x hx
  have small : Finite.support V x / (k:Int) < L + B + 1 := by
    change Finite.plane V k x < _
    omega
  exact Int.le_trans (Finite.support_ge (List.mem_cons_of_mem O hn) x)
    (Int.le_of_lt ((Int.ediv_lt_iff_lt_mul (by omega : (0:Int) < k)).mp small))

theorem StripReady.major (cert : StripReady (res b h) (saturated xs a h) V)
    (shape : Finite.Shape V k h)
    (g : Signed) (phys : Physical b g) (cap : Finite.Capped (Finite.sources xs) a g) :
    ∀ x, g x ≤ h x := by
  obtain ⟨L,lo⟩ := shape.lower
  obtain ⟨U,up⟩ := phys.2
  obtain ⟨z,_,best⟩ := intMax (fun _ => True) (fun x => g x - h x) O trivial
    (U-L) (fun x _ => by have := up x; have := lo x; omega)
  intro x
  have := best x trivial
  apply Int.le_of_not_gt
  intro strict
  have m : 0 < g z - h z := by omega
  let T (y : Site) := g y - h y = g z - h z
  have avoid (y : Site) (hy : T y) (sat : saturated xs a h y) : False := by
    have := cap y sat.1
    have := sat.2
    unfold T at hy
    omega
  have top : ∃ L : Int, ∀ y, T y → h y ≤ L :=
    ⟨U,fun y hy => by have := up y; unfold T at hy; omega⟩
  exact cert.empty avoid (signed_contact phys.1 _ (fun y => best y trivial)) (shape_cap shape top) z rfl

theorem StripNo.sound (h : StripNo b xs a) : ¬ Finite.PinPossible b xs a := by
  obtain ⟨V,k,f,shape,cap,no,cert⟩ := h
  exact fun yes => no (yes.forces cap (cert.major shape))

end Arena.Point
