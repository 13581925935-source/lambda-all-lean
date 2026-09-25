/-
T1: Closure properties of the Lambda_all sublattice of Z^3.

Lambda_o = {k : all components odd},  Lambda_e = {k : all components even},
Lambda_all = Lambda_o ∪ Lambda_e  (the invariant Fourier sublattice of the
Kida flow; see Paper 1 §4 and Paper 2 Theorem 3).

We prove, without any external dependencies (Lean core only):
  (a) Lambda_o + Lambda_o ⊆ Lambda_e
  (b) Lambda_o + Lambda_e ⊆ Lambda_o
  (c) Lambda_e + Lambda_e ⊆ Lambda_e
  (d) Lambda_o ∩ Lambda_e = ∅
and the 5-fold parity selection core:
  (e) a sum of five odd integers is odd, hence nonzero — the algebraic
      obstruction behind S_4 = 0 for purely odd data (Paper 2 Theorem 1).

Note: unlike pseudo-spectral aliasing (which shifts wavenumbers by even
multiples of N and hence preserves parity), floating-point rounding is not
constrained by these lemmas — see the "unstable invariant" DNS finding.
-/

namespace LambdaAll

/-! ## Integer parity -/

def IsEvenI (k : Int) : Prop := k % 2 = 0

def IsOddI (k : Int) : Prop := k % 2 ≠ 0

theorem even_add_even {a b : Int} (ha : IsEvenI a) (hb : IsEvenI b) :
    IsEvenI (a + b) := by
  unfold IsEvenI at *
  omega

theorem odd_add_odd {a b : Int} (ha : IsOddI a) (hb : IsOddI b) :
    IsEvenI (a + b) := by
  unfold IsOddI at *; unfold IsEvenI
  omega

theorem odd_add_even {a b : Int} (ha : IsOddI a) (hb : IsEvenI b) :
    IsOddI (a + b) := by
  unfold IsOddI at *; unfold IsEvenI at *
  omega

theorem even_add_odd {a b : Int} (ha : IsEvenI a) (hb : IsOddI b) :
    IsOddI (a + b) := by
  unfold IsOddI at *; unfold IsEvenI at *
  omega

theorem odd_not_even {a : Int} (ha : IsOddI a) : ¬ IsEvenI a := by
  unfold IsOddI at *; unfold IsEvenI at *
  omega

/-! ## The sublattices of Z^3 -/

/-- All-odd sublattice Λ_o. -/
def InLamO (k : Int × Int × Int) : Prop :=
  IsOddI k.1 ∧ IsOddI k.2.1 ∧ IsOddI k.2.2

/-- All-even sublattice Λ_e. -/
def InLamE (k : Int × Int × Int) : Prop :=
  IsEvenI k.1 ∧ IsEvenI k.2.1 ∧ IsEvenI k.2.2

/-- Λ_all = Λ_o ∪ Λ_e. -/
def InLamAll (k : Int × Int × Int) : Prop := InLamO k ∨ InLamE k

/-- Componentwise addition of lattice points (core-safe: no Prod Add instance). -/
def addP (p q : Int × Int × Int) : Int × Int × Int :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

/-! ## Closure properties (T1 main content) -/

theorem lamO_add_lamO {p q : Int × Int × Int} (hp : InLamO p) (hq : InLamO q) :
    InLamE (addP p q) :=
  ⟨odd_add_odd hp.1 hq.1, odd_add_odd hp.2.1 hq.2.1,
   odd_add_odd hp.2.2 hq.2.2⟩

theorem lamO_add_lamE {p q : Int × Int × Int} (hp : InLamO p) (hq : InLamE q) :
    InLamO (addP p q) :=
  ⟨odd_add_even hp.1 hq.1, odd_add_even hp.2.1 hq.2.1,
   odd_add_even hp.2.2 hq.2.2⟩

theorem lamE_add_lamE {p q : Int × Int × Int} (hp : InLamE p) (hq : InLamE q) :
    InLamE (addP p q) :=
  ⟨even_add_even hp.1 hq.1, even_add_even hp.2.1 hq.2.1,
   even_add_even hp.2.2 hq.2.2⟩

theorem lamE_add_lamO {p q : Int × Int × Int} (hp : InLamE p) (hq : InLamO q) :
    InLamO (addP p q) :=
  ⟨even_add_odd hp.1 hq.1, even_add_odd hp.2.1 hq.2.1,
   even_add_odd hp.2.2 hq.2.2⟩

/-- (a)+(b)+(c): Λ_all is closed under (componentwise) addition. -/
theorem lamAll_add_lamAll {p q : Int × Int × Int}
    (hp : InLamAll p) (hq : InLamAll q) : InLamAll (addP p q) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inr (lamO_add_lamO hp hq)
  · exact Or.inl (lamO_add_lamE hp hq)
  · exact Or.inl (lamE_add_lamO hp hq)
  · exact Or.inr (lamE_add_lamE hp hq)

/-- (d): the two sublattices are disjoint. -/
theorem lamO_disj_lamE {p : Int × Int × Int} (h : InLamO p) : ¬ InLamE p := by
  intro he
  exact odd_not_even h.1 he.1

/-! ## 5-fold parity selection core (T2 layer 1) -/

/-- The sum of five odd integers is odd. -/
theorem five_odds_sum_is_odd (a b c d e : Int)
    (ha : IsOddI a) (hb : IsOddI b) (hc : IsOddI c) (hd : IsOddI d)
    (he : IsOddI e) : IsOddI (a + b + c + d + e) := by
  have hab : IsEvenI (a + b) := odd_add_odd ha hb
  have habc : IsOddI ((a + b) + c) := even_add_odd hab hc
  have habcd : IsEvenI ((a + b + c) + d) := odd_add_odd habc hd
  exact even_add_odd habcd he

/-- A zero-sum 5-tuple cannot consist of five odd integers: the algebraic
core of the parity selection rule (all-odd 5-fold convolutions vanish). -/
theorem five_odds_no_zero_sum (a b c d e : Int)
    (ha : IsOddI a) (hb : IsOddI b) (hc : IsOddI c) (hd : IsOddI d)
    (he : IsOddI e) : a + b + c + d + e ≠ 0 := by
  intro h
  exact odd_not_even (five_odds_sum_is_odd a b c d e ha hb hc hd he)
    (by unfold IsEvenI; omega)

end LambdaAll
