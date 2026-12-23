module
public import EBlocks.Specialize
@[expose] public section
noncomputable section
namespace EBlocks
open Polynomial Finset Matrix Module Submodule Real
open scoped Classical
def zBound (P : ℚ[X][X]) : ℕ :=
  ∑ m : Fin (P.natDegree+1), (P.coeff m.val).natDegree

def commonDen (P : ℚ[X][X]) : ℕ :=
  ∏ m : Fin (P.natDegree+1), ∏ r : Fin (zBound P+1), ((P.coeff m.val).coeff r.val).den

def integerCoeff (P : ℚ[X][X]) (m r : ℕ) : ℤ :=
  let q := (P.coeff m).coeff r
  q.num * (commonDen P / q.den : ℕ)

def heightBound (P : ℚ[X][X]) : ℕ :=
  3 ^ zBound P * ∑ m : Fin (P.natDegree+1), ∑ r : Fin (zBound P+1),
    (integerCoeff P m.val r.val).natAbs

def cleared (P : ℚ[X][X]) := C (commonDen P : ℝ) * spec P

def constantP (P : ℚ[X][X]) := threshold P.natDegree (zBound P) (heightBound P)

variable (P : ℚ[X][X])

theorem common_pos : 0 < (commonDen P : ℝ) := by
  have : 0 < commonDen P := prod_pos fun i _ => prod_pos fun j _ => Rat.den_pos _
  exact_mod_cast this

theorem clear_coeff (m : Fin (P.natDegree+1)) (r : Fin (zBound P+1)) :
    (integerCoeff P m.val r.val:ℝ) = commonDen P * (((P.coeff m.val).coeff r.val):ℝ) := by
  let q := (P.coeff m.val).coeff r.val
  have hd : q.den ∣ commonDen P :=
    dvd_trans (dvd_prod_of_mem (fun i : Fin (zBound P+1) =>
      ((P.coeff m.val).coeff i.val).den) (mem_univ r)) (dvd_prod_of_mem _ (mem_univ m))
  have h : ((commonDen P / q.den : ℕ):ℝ) * q.den = commonDen P := by
    exact_mod_cast Nat.div_mul_cancel hd
  change ((q.num * (commonDen P / q.den : ℕ) : ℤ):ℝ) = commonDen P * (q:ℝ)
  rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc,
    eq_div_iff (show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_ne_zero), mul_assoc,h,mul_comm]

theorem clear_expand (m : Fin (P.natDegree+1)) :
    (cleared P).coeff m.val = ∑ r : Fin (zBound P+1), exp 1 ^ r.val * (integerCoeff P m.val r.val:ℝ) := by
  have h : (P.coeff m.val).natDegree ≤ zBound P := single_le_sum
    (f := fun i : Fin (P.natDegree+1) => (P.coeff i.val).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ m)
  rw [cleared, coeff_C_mul, spec, coeff_map]
  change _ * aeval (exp 1) (P.coeff m.val) = _
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h), ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  rw [clear_coeff, Rat.smul_def]
  ring

end EBlocks
