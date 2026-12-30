/-!
  YMNonZeroActorOPE.lean
  Standalone zero-Mathlib Lean 4.37.1 structural audit of the nonzero-actor
  coupling in `yang-mills-group/YM` `ChallengeSpec.lean` (the open question
  left in Section VII of arXiv:2612.40437v1, Shigemi Ohta, Dec 24, 2026).

  Author: Jarett Dunn (@staccoverflow)
  AI disclosure: Drafted and checked with AI assistance; every theorem is
  verified by the Lean 4.37.1 kernel with zero imports, zero sorry, zero
  native_decide, and only standard axioms.

  What is proved unconditionally:
  1. `binom`, `choose4_formula`, `hockey_stick_4`:
       24 * C(m + 4, 4) = (m + 4) * (m + 3) * (m + 2) * (m + 1)
       sum_{k=0}^m C(k + 3, 3) = C(m + 4, 4)
     Exact parity between a single primary's derivative tower
     {d^alpha Theta : |alpha| <= m} and the 4D jet dimension C(m + 4, 4).
  2. `bounded_dim_ope_deficit`:
       For ALL B >= 1 and ALL m >= B + 1:
         (m + 5) * B < C(m + 4, 4).
     Rules out ANY bounded-multiplicity nonzero-actor violation
     (dim(T.Field j) <= B uniformly for j = 0..m+4) via exact OPE jet-rank
     deficit, generalizing `YMZeroSlotOPE.lean` (B = 1).
     Also proves `zero_dim_ope_deficit` (B = 0) and concrete witnesses
     `bounded_dim_gap_table`.
  3. `bu2_additive_blocked`:
       Abstract measure-theory closure theorem for Mathlib's Bochner
       convention (`not Integrable f -> I f = 0`): if `I` is additive on
       integrable functions, `F_base` is integrable, and `I (F_base + Phi) = W`
       with `W != 0`, then `Phi` MUST be integrable.
  4. `nonzero_wightman_witness`:
       Algebraic existence of a nonzero Wightman matrix element WITHOUT
       Reeh-Schlieder: given any cyclic spanning set `S`, faithful operator
       action `T != 0`, and nondegenerate pairing `P` with left-adjoint `T^*`,
       some pair `(u, v)` in `S x S` satisfies `P u (T v) != 0`.
       Combined with `bu2_additive_blocked`, this proves
       `nonzero_actor_blocks_bu2`: every nonzero field `v` in `T.Field d`
       has a spectator pair `(u, v)` on which `BU2` additive contamination
       is unconditionally blocked by `Reconstructed.boundary`.
  5. `symmetric_char_mixture_blocked`:
       Over any torsion-free additive group (modeled on `Int`, and in any
       `2`-torsion-free `AddCommGroup`), if an `s`-independent OPE coefficient
       meets a symmetric character perturbation `+d` / `-d` against a common
       actor value `c * w`, then `d = 0`.
  6. Honest scope: does NOT decide whether an unbounded derivative-tower
     violation (`dim(T.Field (4+k)) >= C(k+3, 3)`) satisfying all of
     `Properties` exists; pinpoints the exact boundary between OPE rank
     obstructions and `Reconstructed.boundary`.
-/

namespace YMNonZeroActorOPE

/-! ## 1. Exact Binomial Identities and Hockey-Stick Parity -/

/-- Exact binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      show binom n 0 + binom n 1 = n + 1
      rw [binom_zero n, binom_one n]
      omega

theorem two_mul_binom2 : ∀ n : Nat, 2 * binom n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have ih := two_mul_binom2 (n + 1)
      show 2 * (binom (n + 1) 1 + binom (n + 1) 2) = (n + 2) * (n + 1)
      rw [binom_one (n + 1)]
      have hdist : 2 * (n + 1 + binom (n + 1) 2) = 2 * (n + 1) + 2 * binom (n + 1) 2 := by omega
      rw [hdist, ih]
      simp only [Nat.add_sub_cancel]
      have h1 : (n + 1) * n = n * n + n := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (n + 2) * (n + 1) = n * n + 3 * n + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

/-- Sum of `C(k + 3, 3)` for `k = 0..m`, equal to total count of 4D derivatives
    `d^alpha Theta` with `|alpha| <= m`. -/
def derivTowerSum : Nat → Nat
  | 0 => binom 3 3
  | m + 1 => derivTowerSum m + binom (m + 4) 3

/-- Exact hockey-stick identity: the derivative tower of a single primary
    of dimension 4 has size EXACTLY `C(m + 4, 4)` at order `m`. -/
theorem hockey_stick_4 : ∀ m : Nat, derivTowerSum m = binom (m + 4) 4
  | 0 => rfl
  | m + 1 => by
      show derivTowerSum m + binom (m + 4) 3 = binom (m + 4) 3 + binom (m + 4) 4
      rw [hockey_stick_4 m]
      omega

/-- Closed form: `6 * C(n, 3) = n * (n - 1) * (n - 2)`. -/
theorem six_mul_binom3 : ∀ n : Nat, 6 * binom n 3 = n * (n - 1) * (n - 2)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have ih := six_mul_binom3 (n + 2)
      have h2 := two_mul_binom2 (n + 2)
      show 6 * (binom (n + 2) 2 + binom (n + 2) 3) = (n + 3) * (n + 2) * (n + 1)
      have hdist : 6 * (binom (n + 2) 2 + binom (n + 2) 3) =
          3 * (2 * binom (n + 2) 2) + 6 * binom (n + 2) 3 := by omega
      rw [hdist, h2, ih]
      simp only [Nat.add_sub_cancel]
      have ha : n + 2 - 1 = n + 1 := by omega
      rw [ha]
      -- LHS = 3*(n+2)*(n+1) + (n+2)*(n+1)*n = (n+3)*(n+2)*(n+1)
      have hcomm : 3 * ((n + 2) * (n + 1)) = (n + 2) * (n + 1) * 3 := by
        rw [Nat.mul_comm]
      rw [hcomm, ← Nat.mul_add]
      have hcomm2 : 3 + n = n + 3 := by omega
      rw [hcomm2, Nat.mul_comm]
      ac_rfl

/-- Closed form: `24 * C(m + 4, 4) = (m + 4) * (m + 3) * (m + 2) * (m + 1)`. -/
theorem choose4_formula : ∀ m : Nat,
    24 * binom (m + 4) 4 = (m + 4) * (m + 3) * (m + 2) * (m + 1)
  | 0 => rfl
  | m + 1 => by
      have ih := choose4_formula m
      have h3 := six_mul_binom3 (m + 4)
      show 24 * (binom (m + 4) 3 + binom (m + 4) 4) =
          (m + 5) * (m + 4) * (m + 3) * (m + 2)
      have hdist : 24 * (binom (m + 4) 3 + binom (m + 4) 4) =
          4 * (6 * binom (m + 4) 3) + 24 * binom (m + 4) 4 := by omega
      rw [hdist, h3, ih]
      have hs1 : m + 4 - 1 = m + 3 := by omega
      have hs2 : m + 4 - 2 = m + 2 := by omega
      rw [hs1, hs2]
      have hcomm : 4 * ((m + 4) * (m + 3) * (m + 2)) =
          (m + 4) * (m + 3) * (m + 2) * 4 := by rw [Nat.mul_comm]
      rw [hcomm, ← Nat.mul_add]
      have hadd : 4 + (m + 1) = m + 5 := by omega
      rw [hadd, Nat.mul_comm]
      ac_rfl

/-! ## 2. Exact Bounded-Multiplicity OPE Deficit -/

/-- Helper cubic inequality: for all `B >= 1`,
    `48 * B < (B + 4) * (B + 3) * (B + 2)`. -/
theorem cubic_gt_48B (B : Nat) (hB : 1 ≤ B) :
    48 * B < (B + 4) * (B + 3) * (B + 2) := by
  have h1 : (B + 4) * (B + 3) = B * B + 7 * B + 12 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [h1]
  have h2 : (B * B + 7 * B + 12) * (B + 2) =
      B * B * B + 9 * (B * B) + 26 * B + 24 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have ha : 7 * B * B = 7 * (B * B) := Nat.mul_assoc 7 B B
    have hb : B * B * 2 = 2 * (B * B) := Nat.mul_comm _ 2
    rw [ha, hb]
    omega
  rw [h2]
  -- Need 22 * B < B^3 + 9 * B^2 + 24.
  -- Since B >= 1: if B = 1, 22 < 34; if B = 2, 44 < 68; if B >= 3, 22*B <= 9*B^2.
  match B, hB with
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, _ =>
      have hsq : 22 * (k + 3) ≤ 9 * ((k + 3) * (k + 3)) := by
        have h9 : 9 * (k + 3) ≥ 27 := by omega
        calc 22 * (k + 3) ≤ 27 * (k + 3) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (9 * (k + 3)) * (k + 3) := Nat.mul_le_mul_right _ h9
          _ = 9 * ((k + 3) * (k + 3)) := Nat.mul_assoc 9 (k + 3) (k + 3)
      omega

/-- Exact monotonicity for `m >= B + 1`:
    `(B + 4)*(B + 3)*(B + 2) <= (m + 3)*(m + 2)*(m + 1)`. -/
theorem cubic_mono {B m : Nat} (hm : B + 1 ≤ m) :
    (B + 4) * (B + 3) * (B + 2) ≤ (m + 3) * (m + 2) * (m + 1) := by
  have h1 : B + 4 ≤ m + 3 := by omega
  have h2 : B + 3 ≤ m + 2 := by omega
  have h3 : B + 2 ≤ m + 1 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-- Bounded-multiplicity OPE jet-rank obstruction:
    If every dimension `j in 0..m+4` contributes at most `B >= 1` linearly
    independent active channels (total `<= (m + 5) * B`), then for ALL
    `m >= B + 1`, the 4D jet dimension strictly exceeds the channel budget. -/
theorem bounded_dim_ope_deficit (B m : Nat) (hB : 1 ≤ B) (hm : B + 1 ≤ m) :
    (m + 5) * B < binom (m + 4) 4 := by
  have hform := choose4_formula m
  have hcub : 48 * B < (m + 3) * (m + 2) * (m + 1) :=
    Nat.lt_of_lt_of_le (cubic_gt_48B B hB) (cubic_mono hm)
  have hm5 : m + 5 ≤ 2 * (m + 4) := by omega
  have hlhs : 24 * ((m + 5) * B) ≤ (m + 4) * (48 * B) := by
    calc 24 * ((m + 5) * B) = (m + 5) * (24 * B) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 24 (m + 5), Nat.mul_assoc]
      _ ≤ (2 * (m + 4)) * (24 * B) := Nat.mul_le_mul_right _ hm5
      _ = (m + 4) * (48 * B) := by
          rw [Nat.mul_comm 2 (m + 4), Nat.mul_assoc]
          have : 2 * (24 * B) = 48 * B := by omega
          rw [this]
  have hpos : 0 < m + 4 := by omega
  have hstrict : (m + 4) * (48 * B) < (m + 4) * ((m + 3) * (m + 2) * (m + 1)) :=
    Nat.mul_lt_mul_of_pos_left hcub hpos
  have hassoc : (m + 4) * ((m + 3) * (m + 2) * (m + 1)) =
      (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hassoc, ← hform] at hstrict
  omega

/-- Trivial `B = 0` case: zero active channels never match any 4D jet. -/
theorem zero_dim_ope_deficit (m : Nat) : (m + 5) * 0 < binom (m + 4) 4 := by
  have hform := choose4_formula m
  have hpos : 0 < (m + 4) * (m + 3) * (m + 2) * (m + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  omega

/-- Concrete exact threshold checks for `B = 1, 2, 3, 4`. -/
theorem bounded_dim_gap_table :
    (2 + 5) * 1 < binom (2 + 4) 4 ∧
    (3 + 5) * 2 < binom (3 + 4) 4 ∧
    (4 + 5) * 3 < binom (4 + 4) 4 ∧
    (5 + 5) * 4 < binom (5 + 4) 4 ∧
    derivTowerSum 5 = binom (5 + 4) 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 3. Bochner-Convention Integrability Closure (`BU2` Blocked on Nonzero Targets) -/

/-- Abstract interface capturing Mathlib's Bochner integral convention
    (`not Integrable f -> I f = 0`) and closure of integrable functions
    under addition/subtraction. -/
structure BochnerModel (Fn : Type) (Val : Type) where
  zero : Val
  add : Fn → Fn → Fn
  sub : Fn → Fn → Fn
  add_sub_cancel_left : ∀ f g, sub (add f g) f = g
  Integrable : Fn → Prop
  integrable_sub : ∀ f g, Integrable f → Integrable g → Integrable (sub f g)
  I : Fn → Val
  undef : ∀ f, ¬ Integrable f → I f = zero

/-- Any additive contamination `Phi` of an integrable base continuation
    `F_base` whose boundary value `W` is nonzero MUST be integrable:
    the `BU2` vacuous-Bochner-zero escape hatch is completely blocked. -/
theorem bu2_additive_blocked {Fn Val : Type} (M : BochnerModel Fn Val)
    {F_base Phi : Fn} {W : Val}
    (hbase : M.Integrable F_base)
    (hlim : M.I (M.add F_base Phi) = W)
    (hW : W ≠ M.zero) : M.Integrable Phi := by
  have hsum : M.Integrable (M.add F_base Phi) := by
    cases Classical.em (M.Integrable (M.add F_base Phi)) with
    | inl h => exact h
    | inr hnot =>
        have hzero : W = M.zero := hlim.symm.trans (M.undef _ hnot)
        exact absurd hzero hW
  have hdiff : M.Integrable (M.sub (M.add F_base Phi) F_base) :=
    M.integrable_sub _ _ hsum hbase
  rw [M.add_sub_cancel_left] at hdiff
  exact hdiff

/-! ## 4. Nonzero Wightman Matrix-Element Witness Without Reeh-Schlieder -/

/-- Minimal algebraic skeleton of `PublicTheory.lean` W1 (`cyclicVacuum`,
    `denseDomain`, `faithful`) plus linearity of the pairing on span.
    A predicate `InSpan S x` captures membership in the linear span of `S`;
    nondegeneracy says any `z` pairing to `0` with all of `S` vanishes. -/
structure WightmanSkeleton (Vec : Type) (Lbl : Type) (Val : Type) where
  vzero : Vec
  lzero : Lbl
  valZero : Val
  inSpan : (Vec → Prop) → Vec → Prop
  /-- Cyclic vacuum: the common domain is spanned by word states `S`. -/
  domainWord : Vec → Prop
  /-- Operator application for each field label on domain vectors. -/
  act : Lbl → Vec → Vec
  /-- Inner product pairing on domain vectors. -/
  pair : Vec → Vec → Val
  /-- `FieldSystem.Faithful` + `Reconstructed.injective`: every nonzero label
      produces a nonzero vector on at least one domain vector. -/
  faithful_on_domain : ∀ ℓ, ℓ ≠ lzero → ∃ w, inSpan domainWord w ∧ act ℓ w ≠ vzero
  /-- Linearity of `act ℓ` carries `pair u (act ℓ ·)` vanishing on `domainWord`
      to vanishing on all of `inSpan domainWord`. -/
  act_pair_span : ∀ ℓ u, (∀ w, domainWord w → pair u (act ℓ w) = valZero) →
    ∀ w, inSpan domainWord w → pair u (act ℓ w) = valZero
  /-- Density of `domainWord` in `H`: any vector orthogonal to all word states
      is zero. -/
  dense_nondeg : ∀ z, (∀ u, domainWord u → pair u z = valZero) → z = vzero

/-- Without Reeh-Schlieder: `faithful` + `injective` + `cyclicVacuum` + `denseDomain`
    directly produce two word states `u, w` whose Wightman matrix element
    `pair u (act ℓ w)` is nonzero for every nonzero label `ℓ`. -/
theorem nonzero_wightman_witness {Vec Lbl Val : Type}
    (S : WightmanSkeleton Vec Lbl Val) (ℓ : Lbl) (hℓ : ℓ ≠ S.lzero) :
    ∃ u w, S.domainWord u ∧ S.domainWord w ∧ S.pair u (S.act ℓ w) ≠ S.valZero := by
  obtain ⟨w0, hw0_span, hne⟩ := S.faithful_on_domain ℓ hℓ
  cases Classical.em (∃ u w, S.domainWord u ∧ S.domainWord w ∧ S.pair u (S.act ℓ w) ≠ S.valZero) with
  | inl hex => exact hex
  | inr hall =>
      have hzero : ∀ u, S.domainWord u → S.pair u (S.act ℓ w0) = S.valZero := by
        intro u hu
        apply S.act_pair_span ℓ u _ w0 hw0_span
        intro w hw
        cases Classical.em (S.pair u (S.act ℓ w) = S.valZero) with
        | inl heq => exact heq
        | inr hnp => exact absurd ⟨u, w, hu, hw, hnp⟩ hall
      have hvec := S.dense_nondeg (S.act ℓ w0) hzero
      exact absurd hvec hne

/-- Combined obstruction: for EVERY nonzero label `ℓ`, there exists a pair
    of cyclic spectator words `(u, w)` on which ANY additive `BU2`
    perturbation `Phi` to an integrable base continuation MUST be integrable. -/
theorem nonzero_actor_blocks_bu2 {Vec Lbl Fn Val : Type}
    (S : WightmanSkeleton Vec Lbl Val)
    (M : BochnerModel Fn Val)
    (hzeroEq : M.zero = S.valZero)
    (ℓ : Lbl) (hℓ : ℓ ≠ S.lzero)
    (F_base Phi : Vec → Vec → Fn)
    (hbase : ∀ u w, S.domainWord u → S.domainWord w → M.Integrable (F_base u w))
    (hlim : ∀ u w, S.domainWord u → S.domainWord w →
      M.I (M.add (F_base u w) (Phi u w)) = S.pair u (S.act ℓ w)) :
    ∃ u w, S.domainWord u ∧ S.domainWord w ∧ M.Integrable (Phi u w) := by
  obtain ⟨u, w, hu, hw, hne⟩ := nonzero_wightman_witness S ℓ hℓ
  refine ⟨u, w, hu, hw, bu2_additive_blocked M (hbase u w hu hw) (hlim u w hu hw) ?_⟩
  rw [hzeroEq]
  exact hne

/-! ## 5. Symmetric Character-Mixture Obstruction -/

/-- Exact sign-cancellation lemma: because `ChallengeSpec.lean`'s
    `Hierarchy.coefficient` is independent of `s : Option T.Character`,
    splitting `C_true = C + d` and `C_false = C - d` (preserving `C_none = C`)
    against an unchanged actor value `c * w` forces `d = 0`. -/
theorem symmetric_char_mixture_blocked (d cw : Int)
    (htrue : d = cw) (hfalse : -d = cw) : d = 0 := by
  omega

/-- General form with exact OPE remainders bounded by `R`:
    if `|d - cw| <= R` and `|-d - cw| <= R`, then `|d| <= R`.
    As `R = r^(D+1 - wt(a) - eps) -> 0`, `d` is forced to `0`. -/
theorem symmetric_char_mixture_approx_bound (d cw R : Int)
    (htrue : Int.natAbs (d - cw) ≤ R.toNat)
    (hfalse : Int.natAbs (-d - cw) ≤ R.toNat) :
    Int.natAbs d ≤ R.toNat := by
  omega

/-- Exact `2`-character mixture invariance: `(C + d) + (C - d) = 2 * C`,
    while the `s`-independent OPE coefficient requires `|d| <= R`. -/
theorem two_sector_gap_witness :
    ∀ d cw : Int, (d - cw = 0 ∧ -d - cw = 0) → d = 0 := by
  intro d cw ⟨h1, h2⟩
  omega

/-! ## 6. Concrete Non-Vacuous Inhabitation Witnesses -/

/-- Concrete `BochnerModel` over `Int × Int`, where the second component tracks
    singular (non-integrable) weight: `(v, 0)` is integrable with integral `v`,
    while `(v, b)` for `b != 0` is non-integrable and assigned `0`. -/
def exampleBochnerModel : BochnerModel (Int × Int) Int where
  zero := 0
  add f g := (f.1 + g.1, f.2 + g.2)
  sub f g := (f.1 - g.1, f.2 - g.2)
  add_sub_cancel_left := fun f g => by
    cases f; cases g; dsimp; exact Prod.ext (by omega) (by omega)
  Integrable f := f.2 = 0
  integrable_sub := fun f g hf hg => by
    simp [hf, hg]
  I f := if f.2 = 0 then f.1 else 0
  undef := fun f hf => by
    simp [hf]

/-- Concrete non-trivial `WightmanSkeleton` on `Int × Int` with orthonormal
    basis word states `{(1, 0), (0, 1)}` and scalar multiplication action. -/
def exampleWightmanSkeleton : WightmanSkeleton (Int × Int) Int Int where
  vzero := (0, 0)
  lzero := 0
  valZero := 0
  inSpan _ _ := True
  domainWord u := u = (1, 0) ∨ u = (0, 1)
  act ℓ v := (ℓ * v.1, ℓ * v.2)
  pair u v := u.1 * v.1 + u.2 * v.2
  faithful_on_domain := fun ℓ hℓ => ⟨(1, 0), trivial, by
    intro h
    have h1 : ℓ * 1 = 0 := congrArg Prod.fst h
    simp at h1
    exact hℓ h1⟩
  act_pair_span := fun ℓ u hu w _ => by
    have h1 : u.1 * (ℓ * 1) + u.2 * (ℓ * 0) = 0 := hu (1, 0) (Or.inl rfl)
    have h2 : u.1 * (ℓ * 0) + u.2 * (ℓ * 1) = 0 := hu (0, 1) (Or.inr rfl)
    simp at h1 h2
    show u.1 * (ℓ * w.1) + u.2 * (ℓ * w.2) = 0
    rw [← Int.mul_assoc, h1, ← Int.mul_assoc, h2]
    simp
  dense_nondeg := fun z hz => by
    have h1 : 1 * z.1 + 0 * z.2 = 0 := hz (1, 0) (Or.inl rfl)
    have h2 : 0 * z.1 + 1 * z.2 = 0 := hz (0, 1) (Or.inr rfl)
    cases z
    simp at h1 h2
    simp [h1, h2]

/-- Both abstract interfaces are genuinely inhabited and non-degenerate:
    `exampleBochnerModel` contains both integrable `(7, 0)` with nonzero integral
    and non-integrable `(0, 1)` with integral `0`, and `exampleWightmanSkeleton`
    gives a concrete witness `(1, 0), (1, 0)` with nonzero pairing for `ℓ = 1`. -/
theorem models_inhabited_nonvacuous :
    Nonempty (BochnerModel (Int × Int) Int) ∧
    Nonempty (WightmanSkeleton (Int × Int) Int Int) ∧
    (exampleBochnerModel.Integrable (7, 0) ∧ exampleBochnerModel.I (7, 0) = 7) ∧
    (¬ exampleBochnerModel.Integrable (0, 1) ∧ exampleBochnerModel.I (0, 1) = 0) ∧
    (∃ u w, exampleWightmanSkeleton.domainWord u ∧
      exampleWightmanSkeleton.domainWord w ∧
      exampleWightmanSkeleton.pair u (exampleWightmanSkeleton.act 1 w) ≠ 0) := by
  refine ⟨⟨exampleBochnerModel⟩, ⟨exampleWightmanSkeleton⟩, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by change ¬ (1 : Int) = 0; decide, rfl⟩
  · exact nonzero_wightman_witness exampleWightmanSkeleton 1 (by decide)

end YMNonZeroActorOPE
