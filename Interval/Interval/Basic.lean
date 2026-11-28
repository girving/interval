module

public import Interval.Floating.Add
public import Interval.Floating.Abs
public import Interval.Floating.Order
public import Interval.Floating.Scale
public import Interval.Misc.Real
public import Interval.Unbundled

/-!
## 64-bit precision floating point interval arithmetic
-/

@[expose] public section

open Classical
open Pointwise

open Set
open scoped Real

/-!
#### Type definition and basic lemmas
-/

/-- Validity of an `Interval` as a single type -/
structure Interval.Valid (lo hi : Floating) : Prop where
  /-- None or both of our bounds are `nan` -/
  norm : lo = nan ↔ hi = nan
  /-- The interval is nontrivial -/
  le' : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val

 /-- Floating point intervals -/
@[unbox] structure Interval where
  /-- Lower bound -/
  lo : Floating
  /-- Upper bound -/
  hi : Floating
  /-- The interval `[lo,hi]` is valid -/
  v : Interval.Valid lo hi
  deriving DecidableEq

namespace Interval

variable {x y : Interval} {a x' y' : ℝ}

-- Direct access to the fields of `Interval.Valid`
lemma norm (x : Interval) : x.lo = nan ↔ x.hi = nan := x.v.norm
lemma le' (x : Interval) : x.lo ≠ nan → x.hi ≠ nan → x.lo.val ≤ x.hi.val := x.v.le'

/-- Computational version of `Interval.Valid` -/
def valid (lo hi : Floating) : Bool :=
  bif lo == nan then hi == nan else
  hi != nan && lo.ble hi

/-- `Interval.valid` decides `Interval.Valid` -/
lemma valid_iff {lo hi : Floating} : Valid lo hi ↔ valid lo hi = true := by
  rw [valid]
  simp only [Floating.ble_eq_le, Floating.val_le_val, Bool.cond_eq_true_distrib, beq_iff_eq,
    Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro ⟨norm, le⟩
    split_ifs
    all_goals simp_all
  · split_ifs
    · intro _; refine ⟨by simp_all, by simp_all⟩
    · intro ⟨_,_⟩; refine ⟨by simp_all, by simp_all⟩

/-- `Valid` is decidable -/
instance (lo hi : Floating) : Decidable (Valid lo hi) :=
  if v : valid lo hi then .isTrue (valid_iff.mpr v)
  else .isFalse (valid_iff.not.mpr v)

instance : BEq Interval where
  beq x y := x.lo == y.lo && x.hi == y.hi

lemma beq_def {x y : Interval} : (x == y) = (x.lo == y.lo && x.hi == y.hi) := rfl

/-- `Interval` has nice equality -/
instance : LawfulBEq Interval where
  eq_of_beq {x y} e := by
    induction x
    induction y
    simp only [beq_def, Bool.and_eq_true, beq_iff_eq] at e
    simp only [e.1, e.2]
  rfl {x} := by
    induction x
    simp only [beq_def, Bool.and_eq_true, beq_iff_eq, true_and]

/-- The unique `Interval` nan -/
instance : Nan Interval where
  nan := ⟨nan, nan, by simp only, fun _ _ ↦ le_refl _⟩

/-- Intervals are equal iff their components are equal -/
lemma ext_iff {x y : Interval} : x = y ↔ x.lo = y.lo ∧ x.hi = y.hi := by
  induction x; induction y; simp only [mk.injEq]

/-- `Interval` approximates `ℝ` -/
instance : Approx Interval ℝ where
  approx x a := x.lo = nan ∨ x.lo.val ≤ a ∧ a ≤ x.hi.val

-- Avoid accidental expansion of these definitions
@[irreducible] def zero : Interval := ⟨0, 0, by simp only, fun _ _ ↦ le_refl _⟩
@[irreducible] def one : Interval := ⟨1, 1, by simp only, fun _ _ ↦ le_refl _⟩

/-- Zero -/
instance : Zero Interval where
  zero := zero

/-- One -/
instance : One Interval where
  one := one

/-- The width of an interval -/
def size (x : Interval) : Floating := x.hi.sub x.lo true

/-- Use `nan` for `Inhabited` to indicate an error -/
instance : Inhabited Interval where
  default := nan

/-!
#### Basic lemmas
-/

-- Bounds properties of interval arithmetic
@[simp] lemma lo_zero : (0 : Interval).lo = 0 := by decide +kernel
@[simp] lemma hi_zero : (0 : Interval).hi = 0 := by decide +kernel
@[simp] lemma lo_one : (1 : Interval).lo = 1 := by decide +kernel
@[simp] lemma hi_one : (1 : Interval).hi = 1 := by decide +kernel
@[simp] lemma lo_nan : (nan : Interval).lo = nan := rfl
@[simp] lemma hi_nan : (nan : Interval).hi = nan := rfl
@[simp] lemma approx_zero : approx (0 : Interval) a ↔ a = 0 := by
  simp only [approx, lo_zero, le_antisymm_iff, Floating.val_le_val, Floating.val_zero,
    Floating.not_nan_nonneg, hi_zero]
  aesop
@[simp] lemma approx_one : approx (1 : Interval) a ↔ a = 1 := by
  simp only [approx, lo_one, Floating.one_ne_nan, Floating.val_one, hi_one]
  simp only [and_comm, false_or, le_antisymm_iff]

instance : ApproxNan Interval ℝ where
  approx_nan a := by simp only [approx, lo_nan, hi_nan, true_or]

-- Basic `approx` lemmas
instance : ApproxZero Interval ℝ where approx_zero := by simp only [approx_zero]
instance : ApproxZeroIff Interval ℝ where approx_zero_imp x a := by simpa only [approx_zero] using a
instance : ApproxOne Interval ℝ where approx_one := by simp only [approx_one]

/-- `x.lo = nan` if `x = nan` -/
@[simp] lemma lo_eq_nan {x : Interval} : x.lo = nan ↔ x = nan := by
  simp only [ext_iff, lo_nan, hi_nan, iff_self_and]; intro n; rwa [←x.norm]

/-- `x.hi = nan` if `x = nan` -/
@[simp] lemma hi_eq_nan {x : Interval} : x.hi = nan ↔ x = nan := by
  simp only [← x.norm, lo_eq_nan]

/-- If we're not `nan`, our components are not `nan` -/
@[simp] lemma lo_ne_nan {x : Interval} (n : x ≠ nan) : x.lo ≠ nan := by
  contrapose n
  simp only [ext_iff, n, lo_nan, x.norm.mp n, hi_nan, and_self]

/-- If we're not `nan`, our components are not `nan` -/
@[simp] lemma hi_ne_nan {x : Interval} (n : x ≠ nan) : x.hi ≠ nan := by
  contrapose n
  simp only [ext_iff, n, lo_nan, x.norm.mpr n, hi_nan, and_self]

-- We're not nan if lo or hi aren't nan -/
lemma ne_nan_of_lo {x : Interval} (n : x.lo ≠ nan) : x ≠ nan := ne_of_apply_ne lo n
lemma ne_nan_of_hi {x : Interval} (n : x.hi ≠ nan) : x ≠ nan := ne_of_apply_ne hi n

/-- The inequality always holds -/
@[simp] lemma le (x : Interval) : x.lo.val ≤ x.hi.val := by
  by_cases n : x = nan
  · simp only [n, lo_nan, hi_nan, le_refl]
  · exact x.le' (lo_ne_nan n) (hi_ne_nan n)

/-- The raw_inequality always holds -/
@[simp] lemma lo_le_hi (x : Interval) : x.lo ≤ x.hi := by
  simp only [Floating.val_le_val, le]

/-- `Interval` `approx` is `OrdConncted` -/
instance : ApproxConnected Interval ℝ where
  connected x := by
    simp only [approxSet, approx, lo_eq_nan]
    by_cases n : x = nan
    · simp only [n, lo_nan, hi_nan, true_or, Set.ofPred_true, ordConnected_univ]
    · simp only [n, false_or]
      exact ordConnected_Icc

/-- Ignoring `nan`, `x.lo.val` is a lower bound on `approx` -/
lemma lo_le (n : x ≠ nan) (m : approx x a) : x.lo.val ≤ a := by
  simp only [approx, lo_eq_nan, n, false_or] at m; exact m.1

/-- Ignoring `nan`, `x.lo.val` is a lower bound on `approx` -/
lemma le_hi (n : x ≠ nan) (m : approx x a) : a ≤ x.hi.val := by
  simp only [approx, lo_eq_nan, n, false_or] at m; exact m.2

/-- `Interval` always contains `lo` -/
@[approx] lemma lo_mem {x : Interval} : approx x x.lo.val := by
  simp only [approx, lo_eq_nan, le_refl, le, and_self, or_true]

/-- `Interval` always contains `hi` -/
@[approx] lemma hi_mem {x : Interval} : approx x x.hi.val := by
  simp only [approx, lo_eq_nan, le_refl, le, and_self, or_true]

/-- `approx` is a finite interval if we're not `nan` -/
lemma approx_eq_Icc {x : Interval} (n : x ≠ nan) : approx x a ↔ a ∈ Icc x.lo.val x.hi.val := by
  simp only [approx, lo_eq_nan, n, false_or]
  rfl

/-!
### Printing via conversion to `Decimal`
-/

/-- Convert to a decimal interval -/
def decimal (x : Interval) (prec : ℕ) : Decimal.Interval :=
  ⟨x.lo.decimal prec false, x.hi.decimal prec true,
    le_trans (x.lo.decimal_le _) (le_trans x.le (x.hi.le_decimal _))⟩

/-- Convert to a decimal ball for `Repr` -/
def decimalBall (x : Interval) : Decimal.Ball :=
  (x.decimal 25).ball.prec 1

/-- Decimal conversion is conservative, except at `nan` -/
lemma approx_decimal (x : Interval) (prec : ℕ) (n : x ≠ nan) :
    approx x a → approx (x.decimal prec) a := by
  simp only [approx, x.lo_ne_nan n, decimal, false_or, ← mem_Icc]
  apply Icc_subset_Icc (x.lo.decimal_le _) (x.hi.le_decimal _)

/-- Decimal ball conversion is conservative, except at `nan` -/
lemma approx_decimalBall (x : Interval) (n : x ≠ nan) : approx x a → approx x.decimalBall a := by
  intro m
  apply Decimal.Ball.approx_prec
  simp only [Decimal.Interval.approx_ball]
  exact x.approx_decimal 25 n m

/-- We print `Interval` conservatively as `value ± error`/
Uses a verified implementation to compute these values. -/
instance : Repr Interval where
  reprPrec x p :=
    bif x == nan then "nan" else
    reprPrec x.decimalBall p

/-- Print raw representation of an `Interval` -/
instance : Repr (Raw Interval) where
  reprPrec x _ := "⟨" ++ repr (raw x.val.lo) ++ ", " ++ repr (raw x.val.hi) ++ ", _⟩"

/-!
### Propagate nans into both bounds
-/

/-- `mix` is valid -/
lemma valid_mix {lo hi : Floating} (le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val)
    (n : ¬(lo = nan ∨ hi = nan)) : Valid lo hi where
  norm := by simp only [not_or] at n; simp only [n]
  le' := le

/-- Assemble the interval `[lo,hi]`, propagating nans into both components -/
@[irreducible] def mix (lo hi : Floating) (le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val) : Interval :=
  if n : lo = nan ∨ hi = nan then nan else {
    lo := lo
    hi := hi
    v := valid_mix le n }

/-- `mix` propagates `nan` -/
@[simp] lemma mix_nan (x : Floating)
    (le : x ≠ nan → (nan : Floating) ≠ nan → x.val ≤ (nan : Floating).val) :
    mix x nan le = nan := by
  rw [mix]; simp only [or_true, dite_true]

/-- `mix` propagates `nan` -/
@[simp] lemma nan_mix (x : Floating)
    (le : (nan : Floating) ≠ nan → x ≠ nan → (nan : Floating).val ≤ x.val) :
    mix nan x le = nan := by
  rw [mix]; simp only [true_or, dite_true]

/-- `mix` propagates `nan` -/
@[simp] lemma ne_nan_of_mix {lo hi : Floating} {le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val}
    (n : mix lo hi le ≠ nan) : lo ≠ nan ∧ hi ≠ nan := by
  by_cases h : lo = nan ∨ hi = nan
  · rcases h with h | h; repeat simp only [h, nan_mix, mix_nan, ne_eq, not_true_eq_false] at n
  simpa only [ne_eq, not_or] using h

/-- `(mix _ _ _).lo` -/
@[simp] lemma lo_mix {lo hi : Floating} {le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val}
    (n : mix lo hi le ≠ nan) : (mix lo hi le).lo = lo := by
  rcases ne_nan_of_mix n with ⟨n0, n1⟩
  rw [mix]
  simp only [n0, n1, or_self, dite_false]

/-- `(mix _ _ _).hi` -/
@[simp] lemma hi_mix {lo hi : Floating} {le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val}
    (n : mix lo hi le ≠ nan) : (mix lo hi le).hi = hi := by
  rcases ne_nan_of_mix n with ⟨n0, n1⟩
  rw [mix]
  simp only [n0, n1, or_self, dite_false]

/-- `mix` is `nan` iff an argument is -/
@[simp] lemma mix_eq_nan {lo hi : Floating} {le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val} :
    mix lo hi le = nan ↔ lo = nan ∨ hi = nan := by
  rw [mix]
  simp only [dite_eq_left_iff, not_or, ext_iff, lo_nan, hi_nan, and_imp]
  by_cases n : lo = nan ∨ hi = nan
  · simp only [n, iff_true]
    rcases n with n | n
    · simp only [n, not_true_eq_false, true_and, Decidable.not_imp_self, IsEmpty.forall_iff]
    · simp only [n, not_true_eq_false, and_true, IsEmpty.forall_iff, implies_true]
  · simp only [not_or] at n
    simp only [n, not_false_eq_true, and_self, forall_true_left, or_self]

/-- Induction principle for `mix`, separating out the `nan` case.  This is useful since it
    extracts the `le` proof, which is usually complicated. -/
lemma mix_induction {lo hi : Floating} {le : lo ≠ nan → hi ≠ nan → lo.val ≤ hi.val}
    {p : Interval → Prop}
    (bad : p (nan : Interval)) (good : mix lo hi le ≠ nan → p (mix lo hi le)) :
    p (mix lo hi le) := by
  by_cases n : mix lo hi le = nan
  · simp only [n, bad]
  · exact good n

/-!
### Negation
-/

/-- `-x` is valid -/
lemma valid_neg {x : Interval} : Valid (-x.hi) (-x.lo) where
  norm := by simp only [Floating.neg_eq_nan_iff, x.norm]
  le' := by
    intro n0 n1
    simp only [ne_eq, Floating.neg_eq_nan_iff] at n0 n1
    simp only [ne_eq, n0, not_false_eq_true, Floating.val_neg, n1, neg_le_neg_iff,
      x.le' n1 n0]

/-- Negation -/
instance : Neg Interval where
  neg x := {
    lo := -x.hi
    hi := -x.lo
    v := valid_neg }

@[simp] lemma neg_nan : -(nan : Interval) = nan := rfl
@[simp] lemma lo_neg {x : Interval} : (-x).lo = -x.hi := rfl
@[simp] lemma hi_neg {x : Interval} : (-x).hi = -x.lo := rfl

@[simp] lemma approx_neg {x : Interval} : approx (-x) a ↔ approx x (-a) := by
  by_cases n : x = nan
  · simp only [n, neg_nan, approx_nan]
  · simp only [approx, lo_neg, Floating.neg_eq_nan_iff, hi_eq_nan, n, ne_eq, not_false_eq_true,
      Floating.val_neg, hi_neg, lo_eq_nan, and_comm, false_or, le_neg (b := a), neg_le (a := a)]

/-- `neg` respects `approx` -/
instance : ApproxNeg Interval ℝ where
  approx_neg x := by simpa only [approx_neg, subset_refl, neg_neg]

instance : InvolutiveNeg Interval where
  neg_neg x := by simp only [ext_iff, lo_neg, hi_neg, neg_neg, and_self]

/-!
### Union
-/

/-- Union is valid -/
lemma valid_union {x y : Interval} : Valid (min x.lo y.lo) (x.hi.max y.hi) where
  norm := by simp only [Floating.min_eq_nan, lo_eq_nan, Floating.max_eq_nan, hi_eq_nan]
  le' := by
    intro _ n; simp only [ne_eq, Floating.max_eq_nan, hi_eq_nan, not_or] at n
    simp only [Floating.val_min, Floating.val_max (x.hi_ne_nan n.1) (y.hi_ne_nan n.2),
      le_max_iff, min_le_iff, le, true_or, or_true, or_self]

/-- Union -/
instance : Union Interval where
  union x y := {
    lo := min x.lo y.lo
    hi := x.hi.max y.hi  -- Use the version that propagates `nan`
    v := valid_union }

/-- Union propagates `nan` -/
@[simp] lemma union_nan {x : Interval} : x ∪ nan = nan := by
  simp only [Union.union, lo_nan, Floating.val_le_val, Floating.val_nan_le, min_eq_right,
    hi_nan, Floating.max_nan, ext_iff, and_self]

/-- Union propagates `nan` -/
@[simp] lemma nan_union {x : Interval} : nan ∪ x = nan := by
  simp only [Union.union, lo_nan, Floating.val_le_val, Floating.val_nan_le, min_eq_left,
    hi_nan, Floating.nan_max, ext_iff, and_self]

/-- Union propagates `nan` -/
lemma ne_nan_of_union {x y : Interval} (n : x ∪ y ≠ nan) : x ≠ nan ∧ y ≠ nan := by
  contrapose n
  simp only [ne_eq, not_not, not_and_or] at n ⊢
  rcases n with n | n
  all_goals simp [n]

@[simp] lemma union_self (x : Interval) : x ∪ x = x := by
  simp only [Union.union, min_self, Floating.max_self]

/-- `union` is commutative -/
lemma union_comm (x y : Interval) : x ∪ y = y ∪ x := by
  simp only [Union.union, min_comm, Floating.max_comm]

/-- `union` is associative -/
lemma union_assoc (x y z : Interval) : x ∪ y ∪ z = x ∪ (y ∪ z) := by
  simp only [Union.union, min_assoc, Floating.max_assoc]

/-- `union` respects `approx` -/
lemma approx_union_left (ax : approx x a) : approx (x ∪ y) a := by
  simp only [approx, Union.union, or_iff_not_imp_left] at ax ⊢
  intro n
  simp only [Floating.min_eq_nan, lo_eq_nan, not_or] at n
  simp only [lo_eq_nan, n.1, not_false_eq_true, forall_true_left, Floating.val_min, ne_eq,
    hi_eq_nan, n.2, Floating.val_max, min_le_iff, le_max_iff] at ax ⊢
  simp only [ax.1, true_or, ax.2, and_self]

/-- `union` respects `approx` -/
lemma approx_union_right (ay : approx y a) : approx (x ∪ y) a := by
  rw [union_comm]; exact approx_union_left ay

/-- `union` respects `approx` -/
lemma approx_union : approx x a ∨ approx y a → approx (x ∪ y) a := by
  rintro (m | m)
  · exact approx_union_left m
  · exact approx_union_right m

@[simp] lemma lo_union {x y : Interval} : (x ∪ y).lo = min x.lo y.lo := by rfl
@[simp] lemma hi_union {x y : Interval} : (x ∪ y).hi = x.hi.max y.hi := by rfl

/-- `-` commutes with `∪` -/
lemma union_neg {x y : Interval} : -(x ∪ y) = -x ∪ -y := by
  by_cases n : x = nan ∨ y = nan
  · rcases n with n | n; all_goals simp [n]
  simp only [not_or] at n
  rw [ext_iff]
  simp only [lo_neg, hi_union, lo_union, hi_neg, Floating.max, neg_neg, true_and]

/-!
### Intersection

We require a proof that the intersection is nontrivial.  This is harder for the user, but
we expect intersection to mainly be used a tool inside routines such as Newton's method,
where intersections are guaranteed nonempty.

Intersection propagates `nan` weakly: the result is `nan` only if both inputs are.
-/

/-- Intersections are valid -/
lemma valid_inter {x y : Interval} (t : ∃ a : ℝ, approx x a ∧ approx y a)
    : Valid (max x.lo y.lo) (x.hi.naive_min y.hi) where
  norm := by
    simp only [Floating.max_eq_nan', Floating.naive_min_eq_nan, lo_eq_nan, hi_eq_nan]
  le' := by
    intro n _
    simp only [ne_eq, Floating.max_eq_nan', lo_eq_nan, not_and_or] at n
    by_cases xn : x = nan; · simp [xn]
    by_cases yn : y = nan; · simp [yn]
    simp only [Floating.val_naive_max, le_min_iff, max_le_iff, le, true_and, and_true,
      Floating.val_naive_min (x.hi_ne_nan xn) (y.hi_ne_nan yn)]
    rcases t with ⟨a,ax,ay⟩
    simp only [approx, lo_eq_nan, xn, false_or, yn] at ax ay
    exact ⟨by linarith, by linarith⟩

/-- Intersection, requiring a proof that the intersection is nontrivial -/
@[irreducible] def inter (x y : Interval) (t : ∃ a : ℝ, approx x a ∧ approx y a) : Interval where
  lo := max x.lo y.lo
  hi := x.hi.naive_min y.hi
  v := valid_inter t

/-- `inter` drops `nan` -/
@[simp] lemma inter_nan {x : Interval} {t : ∃ a : ℝ, approx x a ∧ approx nan a} :
    x.inter nan t = x := by
  rw [inter]
  simp only [lo_nan, Floating.val_le_val, Floating.val_nan_le, max_eq_left, hi_nan,
    Floating.naive_min_nan]

/-- `inter` drops `nan` -/
@[simp] lemma nan_inter {x : Interval} {t : ∃ a : ℝ, approx nan a ∧ approx x a} :
    (nan : Interval).inter x t = x := by
  rw [inter]
  simp only [lo_nan, Floating.val_le_val, Floating.val_nan_le, max_eq_right, hi_nan,
    Floating.nan_naive_min]

/-- `inter` is only `nan` if both arguments are -/
@[simp] lemma inter_eq_nan {x y : Interval} {t : ∃ a : ℝ, approx x a ∧ approx y a} :
    x.inter y t = nan ↔ x = nan ∧ y = nan := by
  rw [inter]
  simp only [lo_nan, hi_nan, Interval.ext_iff]
  simp only [Floating.max_eq_nan', lo_eq_nan, Floating.naive_min_eq_nan, hi_eq_nan, and_self]

/-- `inter` respects `approx` -/
@[simp] lemma approx_inter_iff {x y : Interval} {t : ∃ a : ℝ, approx x a ∧ approx y a} :
    approx (x.inter y t) a ↔ approx x a ∧ approx y a := by
  by_cases n : x = nan ∨ y = nan
  · rcases n with n | n
    all_goals simp only [n, inter_nan, nan_inter, approx_nan, true_and, and_true]
  simp only [not_or] at n
  rcases n with ⟨xn,yn⟩
  simp only [approx, lo_eq_nan, inter_eq_nan, xn, yn, and_self, false_or]
  rw [inter]
  simp only [Floating.val_naive_max, sup_le_iff,
    Floating.val_naive_min (x.hi_ne_nan xn) (y.hi_ne_nan yn), le_inf_iff]
  aesop

/-- `approx ∈` version of `approx_inter` -/
@[approx] lemma approx_inter {a : ℝ} {x y : Interval} {t : ∃ a : ℝ, approx x a ∧ approx y a}
    (ax : approx x a) (ay : approx y a) : approx (x.inter y t) a := by
  simp only [approx_inter_iff, ax, ay, and_self]

/-- Whether two intervals have a point in common, treating `nan` as everything -/
def overlap (x y : Interval) : Bool :=
  x == nan || y == nan || (x.lo ≤ y.hi && y.lo ≤ x.hi)

/-- Overlapping intervals approximate a common value -/
lemma exists_approx_of_overlap {x y : Interval} (h : x.overlap y) :
    ∃ a : ℝ, approx x a ∧ approx y a := by
  by_cases xn : x = nan
  · exact ⟨y.lo.val, by simp only [xn, approx_nan], lo_mem⟩
  by_cases yn : y = nan
  · exact ⟨x.lo.val, lo_mem, by simp only [yn, approx_nan]⟩
  have h : x.lo.val ≤ y.hi.val ∧ y.lo.val ≤ x.hi.val := by simpa [overlap, xn, yn] using h
  refine ⟨max x.lo.val y.lo.val, ?_, ?_⟩
  · simp [approx_eq_Icc xn, h.2]
  · simp [approx_eq_Icc yn, h.1]

/-- Total intersection: `nan` if the intervals are disjoint. Like `inter`, the result is tighter
than both arguments, and `nan` arguments are dropped. -/
instance : Inter Interval where
  inter x y := if h : x.overlap y then x.inter y (exists_approx_of_overlap h) else nan

lemma inter_def (x y : Interval) :
    x ∩ y = if h : x.overlap y then x.inter y (exists_approx_of_overlap h) else nan := rfl

/-- Total intersection respects `approx` -/
@[approx] lemma approx_inter' {a : ℝ} {x y : Interval} (ax : approx x a) (ay : approx y a) :
    approx (x ∩ y) a := by
  rw [inter_def]
  split_ifs
  · exact approx_inter ax ay
  · simp only [approx_nan]

/-!
### Addition and subtraction
-/

/-- Addition -/
instance instAdd : Add Interval where
  add x y := mix (x.lo.add y.lo false) (x.hi.add y.hi true) (by
    intro ln hn
    exact le_trans (Floating.add_le ln) (le_trans (add_le_add x.le y.le) (Floating.le_add hn)))

/-- Subtraction -/
instance instSub : Sub Interval where
  sub x y := mix (x.lo.sub y.hi false) (x.hi.sub y.lo true) (by
    intro ln hn
    exact le_trans (Floating.sub_le ln) (le_trans (sub_le_sub x.le y.le)
      (Floating.le_sub hn)))

lemma add_def : x + y = mix (x.lo.add y.lo false) (x.hi.add y.hi true) (by
    intro ln hn
    exact le_trans (Floating.add_le ln) (le_trans (add_le_add x.le y.le) (Floating.le_add hn))) :=
  rfl

lemma sub_def : x - y = mix (x.lo.sub y.hi false) (x.hi.sub y.lo true) (by
    intro ln hn
    exact le_trans (Floating.sub_le ln) (le_trans (sub_le_sub x.le y.le)
      (Floating.le_sub hn))) := rfl

-- `+, -` propagate `nan`
@[simp] lemma add_nan {x : Interval} : x + nan = nan := by
  simp only [HAdd.hAdd, Add.add, lo_nan, Floating.add_nan, hi_nan, mix_nan]
@[simp] lemma nan_add {x : Interval} : nan + x = nan := by
  simp only [HAdd.hAdd, Add.add, lo_nan, Floating.nan_add, hi_nan, mix_nan]
@[simp] lemma sub_nan {x : Interval} : x - nan = nan := by
  simp only [HSub.hSub, Sub.sub, hi_nan, Floating.sub_nan, lo_nan, mix_nan]
@[simp] lemma nan_sub {x : Interval} : nan - x = nan := by
  simp only [HSub.hSub, Sub.sub, lo_nan, Floating.nan_sub, hi_nan, mix_nan]
lemma ne_nan_of_add {x y : Interval} (n : x + y ≠ nan) : x ≠ nan ∧ y ≠ nan := by
  contrapose n; simp only [ne_eq, not_and_or, not_not] at n
  rcases n with n | n; repeat simp only [n, nan_add, add_nan]
lemma ne_nan_of_sub {x y : Interval} (n : x - y ≠ nan) : x ≠ nan ∧ y ≠ nan := by
  contrapose n; simp only [ne_eq, not_and_or, not_not] at n
  rcases n with n | n; repeat simp only [n, nan_sub, sub_nan]

/-- `add` respects `approx` -/
instance : ApproxAdd Interval ℝ where
  approx_add {x y x' y'} ax ay := by
    by_cases n : x + y = nan
    · simp only [n, approx_nan]
    simp only [approx, lo_eq_nan, ne_nan_of_add n, false_or, n] at ax ay ⊢
    simp only [add_def, mix_eq_nan, not_or, lo_mix n, hi_mix n] at n ⊢
    constructor
    · exact le_trans (Floating.add_le n.1) (by linarith [ax.1, ay.1])
    · exact le_trans (by linarith [ax.2, ay.2]) (Floating.le_add n.2)

/-- `sub` respects `approx` -/
instance : ApproxSub Interval ℝ where
  approx_sub {x y x' y'} ax ay := by
    by_cases n : x - y = nan
    · simp only [n, approx_nan]
    simp only [approx, lo_eq_nan, ne_nan_of_sub n, n, sub_eq_add_neg, false_or] at ax ay ⊢
    simp only [sub_def, lo_mix n, hi_mix n, mix_eq_nan, not_or] at n ⊢
    constructor
    · exact le_trans (Floating.sub_le n.1) (by linarith [ax.1, ay.1])
    · exact le_trans (by linarith [ax.2, ay.2]) (Floating.le_sub n.2)

/-- `Interval` approximates `ℝ` as an additive group -/
instance : ApproxAddGroup Interval ℝ where

/-- `x - y = x + (-y)` -/
lemma sub_eq_add_neg (x y : Interval) : x - y = x + (-y) := by
  simp only [HSub.hSub, Sub.sub, HAdd.hAdd, Add.add, lo_neg, hi_neg, ext_iff]
  rw [mix, mix]
  simp only [←Floating.sub_eq_add_neg, and_self]

/-- Upper bound on `(x + y).lo` -/
lemma lo_add_le {x y : Interval} (n : x + y ≠ nan) : (x + y).lo.val ≤ x.lo.val + y.lo.val := by
  have h := approx_add (lo_mem (x := x)) (lo_mem (x := y))
  simp only [approx, lo_eq_nan, n, false_or] at h
  exact h.1

/-- Lower bound on `(x + y).hi` -/
lemma le_hi_add {x y : Interval} (n : x + y ≠ nan) : x.hi.val + y.hi.val ≤ (x + y).hi.val := by
  have h := approx_add (hi_mem (x := x)) (hi_mem (x := y))
  simp only [approx, lo_eq_nan, n, false_or] at h
  exact h.2

/-!
### Utility lemmas
-/

/-- Signs must correspond to `x.lo ≤ x.hi` -/
lemma sign_cases (x : Interval) :
    (x.lo.val < 0 ∧ x.hi.val < 0) ∨ (0 ≤ x.lo.val ∧ 0 ≤ x.hi.val) ∨
    (x.lo.val < 0 ∧ 0 ≤ x.hi.val) := by
  by_cases n : x = nan
  · simp only [n, lo_nan, Floating.val_nan_lt_zero, hi_nan, and_self, Floating.not_nan_nonneg,
    and_false, or_self, or_false]
  · by_cases h0 : x.hi.val < 0
    · simp only [trans x.le h0, h0, and_self, true_and, true_or]
    · simp only [h0, and_false, false_or, not_lt.mp h0, and_true]
      apply le_or_gt

/-!
### `Floating → Interval` coersion
-/

/-- `Floating → Interval` is valid -/
lemma valid_coe_floating {x : Floating} : Valid x x where
  norm := by simp only
  le' := by simp only [le_refl, implies_true]

/-- `Floating` converts to `Interval` -/
@[coe] def _root_.Floating.toInterval (x : Floating) : Interval where
  lo := x
  hi := x
  v := valid_coe_floating

/-- `Fixed s` converts to `Interval` -/
instance : Coe Floating Interval where
  coe x := x.toInterval

-- Definition lemmas
@[simp] lemma lo_coe {x : Floating} : (x : Interval).lo = x := rfl
@[simp] lemma hi_coe {x : Floating} : (x : Interval).hi = x := rfl

/-- Coercsion preserves `0` -/
@[simp] lemma coe_zero : ((0 : Floating) : Interval) = 0 := by decide +kernel

/-- Coercsion preserves `1` -/
@[simp] lemma coe_one : ((1 : Floating) : Interval) = 1 := by decide +kernel

/-- Coercion preserves `nan` -/
@[simp] lemma coe_eq_nan {x : Floating} : (x : Interval) = nan ↔ x = nan := by
  simp only [ext_iff, lo_coe, lo_nan, hi_coe, hi_nan, and_self]

/-- Coercion propagates `nan` -/
@[simp] lemma coe_nan : ((nan : Floating) : Interval) = nan := by
  simp only [coe_eq_nan]

/-- Coercion preserves `approx` -/
@[simp] lemma approx_coe_iff {x : Floating} : approx (x : Interval) a ↔ approx x a := by
  simp only [approx, lo_coe, hi_coe, le_antisymm_iff (b := a)]

/-- `mix x x _ = x -/
@[simp] lemma mix_self {x : Floating} {le : x ≠ nan → x ≠ nan → x.val ≤ x.val} :
    mix x x le = x := by
  by_cases n : x = nan
  · simp only [n, mix_nan, coe_nan]
  · rw [mix]
    simp only [n, or_self, dite_false, ext_iff, lo_coe, hi_coe, and_self]

/-- Teach `approx` how to convert `a ∈ approx ↑x` to `a ∈ approx x` -/
@[approx] lemma approx_coe {a : ℝ} {x : Floating} (ax : approx x a) :
    approx (x : Interval) a := by rwa [approx_coe_iff]

/-!
### Absolute value
-/

/-- Absolute value -/
@[irreducible] def abs (x : Interval) : Interval :=
  let a := x.lo.abs
  let b := x.hi.abs
  mix (bif x.lo.n.isNeg != x.hi.n.isNeg then 0 else min a b) (a.max b) (by
    intro n0 n1
    simp only [Floating.val_zero, bif_eq_if, bne_iff_ne, ne_eq, ite_not, Floating.max_eq_nan,
      not_or, apply_ite (f := Floating.val), Floating.val_min] at n0 n1 ⊢
    simp only [Floating.val_max n1.1 n1.2, le_max_iff]
    split_ifs with h
    · simp only [min_le_iff, le_refl, true_or, or_true, or_self]
    · simp only [a, b, Floating.abs_eq_nan] at n1
      simp_all only [not_false_eq_true, ne_eq, Floating.val_abs, abs_nonneg,
                     or_self, a, b])

/-- `x.abs` conserves `nan` -/
@[simp] lemma abs_eq_nan {x : Interval} : x.abs = nan ↔ x = nan := by
  rw [abs]
  simp only [bif_eq_if, bne_iff_ne, ne_eq, ite_not, mix_eq_nan, Floating.max_eq_nan,
    Floating.abs_eq_nan, lo_eq_nan, hi_eq_nan, or_self, or_iff_right_iff_imp]
  split_ifs with h
  · simp only [Floating.min_eq_nan, Floating.abs_eq_nan, lo_eq_nan, hi_eq_nan, or_self, imp_self]
  · simp only [Floating.zero_ne_nan, IsEmpty.forall_iff]

/-- `x.abs` propagates `nan` -/
@[simp] lemma abs_nan : (nan : Interval).abs = nan := by
  simp only [abs_eq_nan]

/-- `abs` is conservative -/
@[approx] lemma approx_abs (ax : approx x a) : approx x.abs |a| := by
  by_cases n : x = nan
  · simp only [n, approx_nan, abs_nan]
  have na : x.abs ≠ nan := by simp only [ne_eq, abs_eq_nan, n, not_false_eq_true]
  rw [abs] at na ⊢
  simp only [bif_eq_if, bne_iff_ne, ne_eq, ite_not, mix_eq_nan, Floating.max_eq_nan,
    Floating.abs_eq_nan, lo_eq_nan, n, hi_eq_nan, or_self, or_false, Floating.isNeg_iff,
    decide_eq_decide, Int64.isNeg] at na
  simp only [approx, lo_eq_nan, n, bif_eq_if, bne_iff_ne, ne_eq, ite_not, mix_eq_nan, na,
    Floating.max_eq_nan, Floating.abs_eq_nan, hi_eq_nan, or_self, not_false_eq_true, lo_mix, hi_mix,
    Floating.val_max, Floating.val_abs, Floating.isNeg_iff, decide_eq_decide, Int64.isNeg,
    false_or] at ax ⊢
  obtain ⟨la,ah⟩ := ax
  rcases x.sign_cases with ⟨ls,hs⟩ | ⟨ls,hs⟩ | ⟨ls,hs⟩
  all_goals try simp only [not_lt.mpr ls]
  all_goals try simp only [not_lt.mpr hs]
  all_goals try simp only [ls, hs, ite_true, ite_false, Floating.val_min,
    Floating.val_abs (x.lo_ne_nan n), Floating.val_abs (x.hi_ne_nan n), Floating.val_zero, true_iff]
  · simp only [abs_of_neg ls, abs_of_neg hs, neg_le_neg_iff, le, min_eq_right, max_eq_left]
    rcases nonpos_or_nonneg a with as | as
    · simp only [abs_of_nonpos as, neg_le_neg_iff]; exact ⟨ah, la⟩
    · simp only [abs_of_nonneg as]; exact ⟨by linarith, by linarith⟩
  · simp only [abs_of_nonneg ls, abs_of_nonneg hs, le, min_eq_left, max_eq_right]
    rcases nonpos_or_nonneg a with as | as
    · simp only [abs_of_nonpos as]; exact ⟨by linarith, by linarith⟩
    · simp only [abs_of_nonneg as]; exact ⟨by linarith, by linarith⟩
  · simp only [abs_of_neg ls, abs_of_nonneg hs, abs_nonneg, le_max_iff, true_and]
    rcases nonpos_or_nonneg a with as | as
    · simp only [abs_of_nonpos as, neg_le_neg_iff]; left; exact la
    · simp only [abs_of_nonneg as]; right; linarith

/-- `abs` preserves nonnegative intervals -/
lemma abs_of_nonneg {x : Interval} (x0 : 0 ≤ x.lo.val) : x.abs = x := by
  by_cases n : x = nan
  · simp only [n, lo_nan, Floating.not_nan_nonneg] at x0
  have na : x.abs ≠ nan := by simp only [ne_eq, abs_eq_nan, n, not_false_eq_true]
  rw [abs] at na ⊢
  rw [ext_iff, lo_mix na, hi_mix na]; clear na
  simp only [Floating.isNeg_iff, bif_eq_if, bne_iff_ne, ne_eq, decide_eq_decide, ite_not,
    not_lt.mpr x0, false_iff, not_lt, le_trans x0 x.le, ite_true, min_def, Floating.val_le_val,
    Floating.abs_of_nonneg x0, Int64.isNeg, Floating.abs_of_nonneg (le_trans x0 x.le), x.le,
    true_and, Floating.max_eq_right x.le (Floating.ne_nan_of_nonneg x0)]

/-- `abs` negates nonpositive intervals -/
lemma abs_of_nonpos {x : Interval} (x0 : x.hi.val ≤ 0) : x.abs = -x := by
  by_cases n : x = nan
  · simp only [n, abs_nan, neg_nan]
  have na : x.abs ≠ nan := by simp only [ne_eq, abs_eq_nan, n, not_false_eq_true]
  rw [abs] at na ⊢
  rw [ext_iff, lo_mix na, hi_mix na]; clear na
  simp only [Floating.isNeg_iff, bif_eq_if, bne_iff_ne, ne_eq, decide_eq_decide, ite_not, lo_neg,
    hi_neg, Int64.isNeg]
  by_cases h0 : x.hi = 0
  · by_cases l0 : x.lo = 0
    · simp only [l0, Floating.val_zero, lt_self_iff_false, h0, le_refl, Floating.abs_of_nonneg,
        min_self, ite_self, Floating.neg_zero, ne_eq, Floating.zero_ne_nan, not_false_eq_true,
        Floating.max_eq_left, and_self]
    · replace l0 : x.lo.val < 0 := Ne.lt_of_le (Floating.val_ne_zero.mpr l0) (le_trans x.le x0)
      simp only [l0, h0, Floating.val_zero, lt_self_iff_false, iff_false, not_true_eq_false,
        Floating.abs_of_nonpos (le_trans x.le x0), le_refl, Floating.abs_of_nonneg, ite_false,
        Floating.neg_zero, true_and]
      apply Floating.max_eq_left
      · simp only [Floating.val_zero, Floating.val_neg (x.lo_ne_nan n), Left.nonneg_neg_iff, l0.le]
      · simp only [ne_eq, Floating.zero_ne_nan, not_false_eq_true]
  · replace h0 : x.hi.val < 0 := Ne.lt_of_le (Floating.val_ne_zero.mpr h0) x0
    have l0 : x.lo.val < 0 := lt_of_le_of_lt x.le h0
    simp only [l0, h0, ite_true]
    rw [min_eq_right, Floating.max_eq_left, Floating.abs_of_nonpos h0.le,
      Floating.abs_of_nonpos l0.le]
    · simp only [and_self]
    · simp only [Floating.abs_of_nonpos h0.le, Floating.abs_of_nonpos l0.le,
        Floating.val_neg (x.lo_ne_nan n), Floating.val_neg (x.hi_ne_nan n), neg_le_neg_iff, x.le]
    · simpa only [ne_eq, Floating.abs_eq_nan, hi_eq_nan]
    · simp only [Floating.abs_of_nonpos h0.le, Floating.abs_of_nonpos l0.le,
        Floating.val_neg (x.lo_ne_nan n), Floating.val_neg (x.hi_ne_nan n), neg_le_neg_iff, x.le,
        Floating.val_le_val]

/-- `x.abs` is nonneg if `x ≠ nan` -/
lemma abs_nonneg {x : Interval} (n : x ≠ nan) : 0 ≤ x.abs.lo.val := by
  have na : x.abs ≠ nan := by simp only [ne_eq, abs_eq_nan, n, not_false_eq_true]
  rw [abs] at na ⊢; rw [lo_mix na]; clear na
  simp only [bif_eq_if, bne_iff_ne, ne_eq, ite_not, ge_iff_le]
  split_ifs
  · simp only [Floating.val_min, le_min_iff, Floating.abs_nonneg (x.lo_ne_nan n),
      Floating.abs_nonneg (x.hi_ne_nan n), and_self]
  · simp only [Floating.val_zero, le_refl]

/-- `x.abs.lo` is pos if inputs are not `nan` or `0` and have the same sign -/
lemma abs_pos {x : Interval} (n : x ≠ nan) (l0 : x.lo ≠ 0) (lh : x.lo.val < 0 ↔ x.hi.val < 0) :
    0 < x.abs.lo.val := by
  refine Ne.lt_of_le (Ne.symm ?_) (abs_nonneg n)
  have na : x.abs ≠ nan := by simp only [ne_eq, abs_eq_nan, n, not_false_eq_true]
  rw [abs] at na ⊢; rw [lo_mix na]; clear na
  simp only [Floating.isNeg_iff, min_def, Floating.val_le_val, bif_eq_if, bne_iff_ne, ne_eq,
    decide_eq_decide, ite_not, Int64.isNeg]
  by_cases z : x.lo.val < 0
  · simp only [z, lh.mp z, Floating.abs_of_nonpos z.le, Floating.val_neg (x.lo_ne_nan n),
      Floating.abs_of_nonpos (lh.mp z).le, Floating.val_neg (x.hi_ne_nan n), neg_le_neg_iff,
      ite_true]
    split_ifs
    · simp only [Floating.val_neg (x.lo_ne_nan n), neg_eq_zero, z.ne, not_false_eq_true]
    · simp only [Floating.val_neg (x.hi_ne_nan n), neg_eq_zero, (lh.mp z).ne, not_false_eq_true]
  · simp only [not_lt] at z
    have z1 : 0 ≤ x.hi.val := le_trans z x.le
    simpa only [not_lt.mpr z, not_lt.mpr z1, Floating.abs_of_nonneg z, Floating.abs_of_nonneg z1,
      le, ite_true, Floating.val_eq_zero, ne_eq]

/-- If an interval doesn't contain zero, its absolute value is positive -/
lemma abs_pos_of_not_zero_mem {x : Interval} (z : ¬approx x (0 : ℝ)) : 0 < x.abs.lo.val := by
  by_cases n : x = nan
  · simp only [n, approx_nan, not_true_eq_false] at z
  apply abs_pos n
  · contrapose z; simp only [← Floating.val_eq_zero] at z
    simp only [← z, lo_mem]
  · simp only [approx, lo_eq_nan, n, false_or, not_and, not_le] at z
    by_cases l0 : x.lo.val < 0
    · simpa only [l0, l0.le, true_iff, true_implies] using z
    · simp only [l0, false_iff, not_lt]
      simp only [not_lt] at l0
      exact le_trans l0 x.le

/-!
### Check if an interval contains zero
-/

/-- Determine whether `0 ∈ approx x` -/
@[irreducible] def zero_mem (x : Interval) : Bool :=
  x.lo == 0 || x == nan || x.lo.n.isNeg != x.hi.n.isNeg

/-- Mathematical definition of `zero_mem` -/
@[simp] lemma zero_mem_eq (x : Interval) : x.zero_mem = decide (approx x (0 : ℝ)) := by
  rw [zero_mem]
  simp only [Floating.isNeg_iff, Bool.beq_eq_decide_eq, approx, ← Bool.decide_or, Int64.isNeg]
  by_cases n : x = nan
  · simp [n]
  · simp only [n, or_false, lo_eq_nan, Bool.decide_and, ← Floating.val_eq_zero, false_or]
    by_cases l0 : x.lo.val = 0
    · simpa only [l0, decide_true, lt_self_iff_false, decide_false, Bool.false_xor, Bool.true_or,
        le_refl, Bool.true_and, true_eq_decide_iff] using x.le
    · simp only [l0, decide_false, Bool.false_or]
      by_cases ln : x.lo.val < 0
      · simp only [ln, decide_true, Bool.true_xor, ln.le, Bool.true_and]
        simp only [←not_lt, decide_not]
      · simp only [ln, decide_false, Bool.false_xor]
        simp only [not_lt] at ln
        have lt := ln.lt_of_ne (Ne.symm l0)
        simp only [not_le.mpr lt, decide_false, Bool.false_and, decide_eq_false_iff_not, not_lt,
          le_trans ln x.le]

/-- If we don't contain zero, each endpoint is negative iff the other is -/
@[simp] lemma lo_lt_zero_iff_hi_lt_zero {x : Interval} (z : ¬approx x (0 : ℝ)) :
    x.lo.val < 0 ↔ x.hi.val < 0 := by
  by_cases n : x = nan
  · simp only [n, approx_nan, not_true_eq_false] at z
  · simp only [approx, lo_eq_nan, n, false_or, not_and, not_le] at z
    have le := x.le
    all_goals { constructor; all_goals { intro h; grind } }

/-!
### Grow an interval by an upper error bound
-/

/-- `error` is valid -/
lemma valid_error {e : Floating} (e0 : ¬e.n.isNeg) : Valid (-e) e where
  norm := by simp only [Floating.neg_eq_nan_iff]
  le' := by
    intro _ n
    simp only [Int64.isNeg, Floating.isNeg_iff, decide_eq_true_eq, not_lt] at e0
    simp only [Floating.val_neg n, neg_le_self_iff, e0]

/-- A symmetric error interval around zero: `[-e, e]` -/
@[irreducible] def error (e : Floating) : Interval :=
  bif e == nan then nan else
  if e0 : e.n.isNeg then 0 else {
    lo := -e
    hi := e
    v := valid_error e0 }

-- Grow an interval by an error bound -/
@[irreducible] def grow (x : Interval) (e : Floating) : Interval :=
  x + error e

/-- `error` propagates `nan` -/
@[simp] lemma error_nan : error (nan : Floating) = nan := by
  rw [error]; simp only [beq_self_eq_true, Bool.cond_true]

/-- `error` propagates `nan` -/
lemma ne_nan_of_error {e : Floating} (n : error e ≠ nan) : e ≠ nan := by
  contrapose n; simp only [n, error_nan]

/-- `grow` propagates `nan` -/
@[simp] lemma grow_nan {x : Interval} : x.grow nan = nan := by
  rw [grow]; simp only [error_nan, add_nan]

/-- `grow` propagates `nan` -/
@[simp] lemma nan_grow {e : Floating} : (nan : Interval).grow e = nan := by
  rw [grow]; simp only [nan_add]

lemma lo_error_le (e : Floating) : (error e).lo.val ≤ -e.val := by
  rw [error]
  simp only [bif_eq_if, beq_iff_eq]
  split_ifs with n e0
  · simp only [lo_nan, n]
    trans 0
    · exact Floating.val_nan_lt_zero.le
    · simp only [Left.nonneg_neg_iff]; exact Floating.val_nan_lt_zero.le
  · simp only [Int64.isNeg, Floating.isNeg_iff, decide_eq_true_eq] at e0
    simp only [lo_zero, Floating.val_zero, Left.nonneg_neg_iff, e0.le]
  · simp only [le_refl, Floating.val_neg n]

lemma le_hi_error (e : Floating) : e.val ≤ (error e).hi.val := by
  rw [error]
  simp only [Floating.isNeg_iff, decide_eq_true_eq, bif_eq_if, beq_iff_eq, Int64.isNeg]
  split_ifs with n e0
  · simp only [n, hi_nan, le_refl]
  · simp only [hi_zero, Floating.val_zero, e0.le]
  · simp only [le_refl]

 /-- How to prove `y ∈ approx (x.grow e)` -/
lemma approx_grow {y z b : ℝ} {x : Interval} {e : Floating} (yz : |y - z| ≤ b)
    (be : e ≠ nan → b ≤ e.val) (zx : approx x z) : approx (x.grow e) y := by
  rw [grow]
  simp only [approx, lo_eq_nan, or_iff_not_imp_left]
  intro n
  simp only [abs_le, neg_le_sub_iff_le_add, tsub_le_iff_right, approx, lo_eq_nan,
    (ne_nan_of_add n).1, false_or] at yz zx
  specialize be (ne_nan_of_error (ne_nan_of_add n).2)
  constructor
  · exact le_trans (lo_add_le n) (by linarith [lo_error_le e])
  · exact le_trans (by linarith [le_hi_error e]) (le_hi_add n)

/-!
### Unbundled instances
-/

instance : NegZeroClass' Interval where
  neg_zero' := by decide +kernel

instance : AddZeroClass' Interval where
  zero_add' x := by
    by_cases n : x = nan
    · simp only [n, add_nan]
    · rw [Interval.ext_iff]
      simp only [add_def, lo_zero, Floating.zero_add, hi_zero]
      rw [Interval.lo_mix, Interval.hi_mix]
      all_goals simp [n]
  add_zero' x := by
    by_cases n : x = nan
    · simp only [n, nan_add]
    · rw [Interval.ext_iff]
      simp only [add_def, hi_zero, Floating.add_zero, lo_zero]
      rw [Interval.lo_mix, Interval.hi_mix]
      all_goals simp [n]

instance : SubZeroClass Interval where
  zero_sub' x := by
    by_cases n : x = nan
    · simp only [n, sub_nan, neg_nan]
    · rw [Interval.ext_iff]
      simp only [sub_def, lo_zero, Floating.zero_sub, hi_zero, lo_neg, hi_neg]
      rw [Interval.lo_mix, Interval.hi_mix]
      all_goals simp [n]
  sub_zero' x := by
    by_cases n : x = nan
    · simp only [n, nan_sub]
    · rw [Interval.ext_iff]
      simp only [sub_def, hi_zero, Floating.sub_zero, lo_zero]
      rw [Interval.lo_mix, Interval.hi_mix]
      all_goals simp [n]
