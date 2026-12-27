module

public import Cpc.Logos
import all Cpc.Logos

/-!
# Named arms of the int-blasting programs

The arms of the functions that `Cpc/Logos.lean` has for the programs of
`bv_intblast_step`, named `<function>_<arm>_eq` as in `Proofs/EoArms.lean`.
-/

public section

open Eo
open SmtEval

namespace BvIntblastSupport

/-! ## `__bv_intblast_and` -/

/-- The arm where no argument is `Stuck` of `__bv_intblast_and`. -/
theorem bv_intblast_and_main_eq :
    ∀ (x x_1 x_2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_and x x_1 x_2 =
            __bv_intblast_and_sum x x_1
              (__eo_requires (__eo_is_neg x_2) (Term.Boolean false)
                (__iota_rec (__eo_list_repeat (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral 0) x_2)
                  (Term.Numeral 0)))
              (Term.Numeral 0) := by
  intros; simp only [__bv_intblast_and]

/-! ## `__bv_intblast_or` -/

/-- The arm where no argument is `Stuck` of `__bv_intblast_or`. -/
theorem bv_intblast_or_main_eq :
    ∀ (x x_1 x_2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_or x x_1 x_2 =
            __eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.mod_total)
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.neg)
                    (__eo_mk_apply
                      (Term.Apply (Term.UOp UserOp.mod_total)
                        (Term.Apply (Term.Apply (Term.UOp UserOp.plus) x)
                          (Term.Apply (Term.Apply (Term.UOp UserOp.plus) x_1) (Term.Numeral 0))))
                      (__eo_ite (__eo_is_z x_2)
                        (__eo_ite (__eo_is_neg x_2) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) x_2))
                        (Term.Apply (Term.UOp UserOp.int_pow2) x_2))))
                  (__bv_intblast_and x x_1 x_2)))
              (__eo_ite (__eo_is_z x_2) (__eo_ite (__eo_is_neg x_2) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) x_2))
                (Term.Apply (Term.UOp UserOp.int_pow2) x_2)) := by
  intros; simp only [__bv_intblast_or]

/-! ## `__bv_intblast_shift` -/

/-- The arm where no argument is `Stuck` of `__bv_intblast_shift`. -/
theorem bv_intblast_shift_main_eq :
    ∀ (x x_1 x_2 x_3 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          (x_3 = Term.Stuck → False) →
            __bv_intblast_shift x x_1 x_2 x_3 =
              __bv_intblast_shift_rec x x_1 x_2
                (__eo_requires (__eo_is_neg x_3) (Term.Boolean false)
                  (__iota_rec (__eo_list_repeat (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral 0) x_3)
                    (Term.Numeral 0)))
                x_3 (Term.Numeral 0) := by
  intros; simp only [__bv_intblast_shift]

/-! ## `__bv_intblast_and_sum` -/

/-- The arm for the end of the list of `__bv_intblast_and_sum`. -/
theorem bv_intblast_and_sum_nil_eq :
    ∀ (x x_1 x_2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_and_sum x x_1 (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) (Term.UOp UserOp.Int)) x_2 = x_2 := by
  intros; simp only [__bv_intblast_and_sum]

/-- The arm for an element of the list of `__bv_intblast_and_sum`. -/
theorem bv_intblast_and_sum_cons_eq :
    ∀ (x x_1 x_2 i is : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_and_sum x x_1 (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) i) is) x_2 =
            __bv_intblast_and_sum x x_1 is
              (__eo_mk_apply (Term.Apply (Term.UOp UserOp.plus) x_2)
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.plus)
                    (__eo_mk_apply
                      (__eo_mk_apply (Term.UOp UserOp.mult)
                        (__eo_ite (__eo_is_z i) (__eo_ite (__eo_is_neg i) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) i))
                          (Term.Apply (Term.UOp UserOp.int_pow2) i)))
                      (__eo_mk_apply
                        (__eo_mk_apply (Term.UOp UserOp.mult)
                          (__eo_mk_apply
                            (__eo_mk_apply
                              (__eo_mk_apply (Term.UOp UserOp.ite)
                                (__eo_mk_apply
                                  (__eo_mk_apply (Term.UOp UserOp.and)
                                    (__eo_mk_apply
                                      (__eo_mk_apply (Term.UOp UserOp.eq)
                                        (__eo_mk_apply
                                          (__eo_mk_apply (Term.UOp UserOp.mod_total)
                                            (__eo_mk_apply (Term.Apply (Term.UOp UserOp.div_total) x)
                                              (__eo_ite (__eo_is_z i)
                                                (__eo_ite (__eo_is_neg i) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) i))
                                                (Term.Apply (Term.UOp UserOp.int_pow2) i))))
                                          (Term.Numeral 2)))
                                      (Term.Numeral 1)))
                                  (__eo_mk_apply
                                    (__eo_mk_apply (Term.UOp UserOp.and)
                                      (__eo_mk_apply
                                        (__eo_mk_apply (Term.UOp UserOp.eq)
                                          (__eo_mk_apply
                                            (__eo_mk_apply (Term.UOp UserOp.mod_total)
                                              (__eo_mk_apply (Term.Apply (Term.UOp UserOp.div_total) x_1)
                                                (__eo_ite (__eo_is_z i)
                                                  (__eo_ite (__eo_is_neg i) (Term.Numeral 0)
                                                    (__eo_pow (Term.Numeral 2) i))
                                                  (Term.Apply (Term.UOp UserOp.int_pow2) i))))
                                            (Term.Numeral 2)))
                                        (Term.Numeral 1)))
                                    (Term.Boolean true))))
                              (Term.Numeral 1))
                            (Term.Numeral 0)))
                        (Term.Numeral 1))))
                  (Term.Numeral 0))) := by
  intros; simp only [__bv_intblast_and_sum]

/-! ## `__bv_intblast_shift_rec` -/

/-- The arm for the end of the list of `__bv_intblast_shift_rec`. -/
theorem bv_intblast_shift_rec_nil_eq :
    ∀ (x x_1 x_2 x_3 x_4 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          (x_3 = Term.Stuck → False) →
            (x_4 = Term.Stuck → False) →
              __bv_intblast_shift_rec x x_1 x_2 (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) (Term.UOp UserOp.Int))
                  x_3 x_4 =
                x_4 := by
  intros; simp only [__bv_intblast_shift_rec]

/-- The arm for an element of the list of `__bv_intblast_shift_rec`. -/
theorem bv_intblast_shift_rec_cons_eq :
    ∀ (x x_1 x_2 x_3 x_4 i is : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          (x_3 = Term.Stuck → False) →
            (x_4 = Term.Stuck → False) →
              __bv_intblast_shift_rec x x_1 x_2 (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) i) is)
                  x_3 x_4 =
                __bv_intblast_shift_rec x x_1 x_2 is x_3
                  (__eo_mk_apply
                    (__eo_mk_apply (Term.Apply (Term.UOp UserOp.ite) (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x_1) i))
                      (__eo_ite x_2
                        (__eo_mk_apply
                          (__eo_mk_apply (Term.UOp UserOp.mod_total)
                            (__eo_mk_apply (Term.Apply (Term.UOp UserOp.mult) x)
                              (__eo_mk_apply
                                (__eo_mk_apply (Term.UOp UserOp.mult)
                                  (__eo_ite (__eo_is_z i)
                                    (__eo_ite (__eo_is_neg i) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) i))
                                    (Term.Apply (Term.UOp UserOp.int_pow2) i)))
                                (Term.Numeral 1))))
                          (__eo_ite (__eo_is_z x_3)
                            (__eo_ite (__eo_is_neg x_3) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) x_3))
                            (Term.Apply (Term.UOp UserOp.int_pow2) x_3)))
                        (__eo_mk_apply (Term.Apply (Term.UOp UserOp.div_total) x)
                          (__eo_ite (__eo_is_z i)
                            (__eo_ite (__eo_is_neg i) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) i))
                            (Term.Apply (Term.UOp UserOp.int_pow2) i)))))
                    x_4) := by
  intros; simp only [__bv_intblast_shift_rec]

/-! ## `__bv_intblast_apply_binary` -/

/-- The arm for `bvor` of `__bv_intblast_apply_binary`. -/
theorem bv_intblast_apply_binary_bvor_eq :
    ∀ (x x_1 x_2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_apply_binary (Term.UOp UserOp.bvor) x x_1 x_2 = __bv_intblast_or x x_1 x_2 := by
  intros; simp only [__bv_intblast_apply_binary]

/-- The arm for `bvxor` of `__bv_intblast_apply_binary`. -/
theorem bv_intblast_apply_binary_bvxor_eq :
    ∀ (x x_1 x_2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_apply_binary (Term.UOp UserOp.bvxor) x x_1 x_2 =
            __eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.mod_total)
                (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_intblast_or x x_1 x_2))
                  (__bv_intblast_and x x_1 x_2)))
              (__eo_ite (__eo_is_z x_2) (__eo_ite (__eo_is_neg x_2) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) x_2))
                (Term.Apply (Term.UOp UserOp.int_pow2) x_2)) := by
  intros; simp only [__bv_intblast_apply_binary]

/-- The arm for `bvand` of `__bv_intblast_apply_binary`. -/
theorem bv_intblast_apply_binary_bvand_eq :
    ∀ (x x_1 x_2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        (x_2 = Term.Stuck → False) →
          __bv_intblast_apply_binary (Term.UOp UserOp.bvand) x x_1 x_2 = __bv_intblast_and x x_1 x_2 := by
  intros; simp only [__bv_intblast_apply_binary]

/-! ## `__bv_mk_intblast_step` -/

/-- The arm for `eq` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_eq_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a1) a2) =
      __eo_ite (__bv_intblast_is_bv_type (__eo_typeof a1))
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term a1))
          (__bv_mk_intblast_step_term a2))
        (__bv_mk_intblast_step_non_bv (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a1) a2)) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvult` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvult_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvult) a1) a2) =
      __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1)) (__bv_mk_intblast_step_term a2) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvslt` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvslt_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.lt)
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
            (__eo_mk_apply
              (__eo_mk_apply
                (__eo_mk_apply (Term.UOp UserOp.ite)
                  (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                    (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                      (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                        (Term.Numeral 0)
                        (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                      (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                        (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                (Term.Numeral 0))
              (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                  (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
          (__eo_mk_apply
            (__eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.ite)
                (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                  (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                    (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                      (Term.Numeral 0)
                      (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                    (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                      (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
              (Term.Numeral 0))
            (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
              (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2)))))) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvuaddo` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvuaddo_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.geq)
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a1))
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a2)) (Term.Numeral 0))))
        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvsaddo` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvsaddo_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.or)
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.geq)
              (__eo_mk_apply
                (__eo_mk_apply (Term.UOp UserOp.plus)
                  (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
                    (__eo_mk_apply
                      (__eo_mk_apply
                        (__eo_mk_apply (Term.UOp UserOp.ite)
                          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                (Term.Numeral 0)
                                (__eo_pow (Term.Numeral 2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                        (Term.Numeral 0))
                      (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                        (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                          (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                        (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.plus)
                    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
                      (__eo_mk_apply
                        (__eo_mk_apply
                          (__eo_mk_apply (Term.UOp UserOp.ite)
                            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                              (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                  (Term.Numeral 0)
                                  (__eo_pow (Term.Numeral 2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                                (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
                          (Term.Numeral 0))
                        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
                          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
                          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2)))))))
                  (Term.Numeral 0))))
            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.or)
            (__eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.lt)
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.plus)
                    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
                      (__eo_mk_apply
                        (__eo_mk_apply
                          (__eo_mk_apply (Term.UOp UserOp.ite)
                            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                              (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                  (Term.Numeral 0)
                                  (__eo_pow (Term.Numeral 2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                                (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                          (Term.Numeral 0))
                        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
                  (__eo_mk_apply
                    (__eo_mk_apply (Term.UOp UserOp.plus)
                      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
                        (__eo_mk_apply
                          (__eo_mk_apply
                            (__eo_mk_apply (Term.UOp UserOp.ite)
                              (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                                (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                  (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                    (Term.Numeral 0)
                                    (__eo_pow (Term.Numeral 2)
                                      (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                                  (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
                            (Term.Numeral 0))
                          (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
                            (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                              (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
                            (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2)))))))
                    (Term.Numeral 0))))
              (__eo_mk_apply (Term.UOp UserOp.__eoo_neg_2)
                (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                  (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                    (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                  (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))))))
          (Term.Boolean false)) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvumulo` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvumulo_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.geq)
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult) (__bv_mk_intblast_step_term a1))
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult) (__bv_mk_intblast_step_term a2)) (Term.Numeral 1))))
        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvsmulo` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvsmulo_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.or)
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.geq)
              (__eo_mk_apply
                (__eo_mk_apply (Term.UOp UserOp.mult)
                  (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
                    (__eo_mk_apply
                      (__eo_mk_apply
                        (__eo_mk_apply (Term.UOp UserOp.ite)
                          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                (Term.Numeral 0)
                                (__eo_pow (Term.Numeral 2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                        (Term.Numeral 0))
                      (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                        (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                          (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                        (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.mult)
                    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
                      (__eo_mk_apply
                        (__eo_mk_apply
                          (__eo_mk_apply (Term.UOp UserOp.ite)
                            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                              (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                  (Term.Numeral 0)
                                  (__eo_pow (Term.Numeral 2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                                (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
                          (Term.Numeral 0))
                        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
                          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
                          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2)))))))
                  (Term.Numeral 1))))
            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.or)
            (__eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.lt)
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.mult)
                    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
                      (__eo_mk_apply
                        (__eo_mk_apply
                          (__eo_mk_apply (Term.UOp UserOp.ite)
                            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                              (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                  (Term.Numeral 0)
                                  (__eo_pow (Term.Numeral 2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                                (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                          (Term.Numeral 0))
                        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
                  (__eo_mk_apply
                    (__eo_mk_apply (Term.UOp UserOp.mult)
                      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
                        (__eo_mk_apply
                          (__eo_mk_apply
                            (__eo_mk_apply (Term.UOp UserOp.ite)
                              (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                                (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                  (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                    (Term.Numeral 0)
                                    (__eo_pow (Term.Numeral 2)
                                      (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                                  (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
                            (Term.Numeral 0))
                          (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
                            (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                              (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
                            (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2)))))))
                    (Term.Numeral 1))))
              (__eo_mk_apply (Term.UOp UserOp.__eoo_neg_2)
                (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                  (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                    (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                  (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))))))
          (Term.Boolean false)) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvusubo` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvusubo_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) a1) a2) =
      __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1)) (__bv_mk_intblast_step_term a2) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The arm for `bvssubo` of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_bvssubo_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.or)
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.geq)
              (__eo_mk_apply
                (__eo_mk_apply (Term.UOp UserOp.neg)
                  (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
                    (__eo_mk_apply
                      (__eo_mk_apply
                        (__eo_mk_apply (Term.UOp UserOp.ite)
                          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                (Term.Numeral 0)
                                (__eo_pow (Term.Numeral 2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                        (Term.Numeral 0))
                      (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                        (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                          (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                        (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
                (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
                  (__eo_mk_apply
                    (__eo_mk_apply
                      (__eo_mk_apply (Term.UOp UserOp.ite)
                        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                          (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                            (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                              (Term.Numeral 0)
                              (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                            (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                              (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
                      (Term.Numeral 0))
                    (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
                      (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                        (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
                      (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2))))))))
            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.or)
            (__eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.lt)
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.neg)
                    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a1))
                      (__eo_mk_apply
                        (__eo_mk_apply
                          (__eo_mk_apply (Term.UOp UserOp.ite)
                            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                              (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                                  (Term.Numeral 0)
                                  (__eo_pow (Term.Numeral 2)
                                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                                (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
                          (Term.Numeral 0))
                        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))))
                  (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) (__bv_mk_intblast_step_term a2))
                    (__eo_mk_apply
                      (__eo_mk_apply
                        (__eo_mk_apply (Term.UOp UserOp.ite)
                          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a2))
                            (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                              (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1))))
                                (Term.Numeral 0)
                                (__eo_pow (Term.Numeral 2)
                                  (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))
                              (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                                (__eo_add (__bv_bitwidth (__eo_typeof a2)) (Term.Numeral (-1)))))))
                        (Term.Numeral 0))
                      (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a2)))
                        (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a2))) (Term.Numeral 0)
                          (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a2))))
                        (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a2))))))))
              (__eo_mk_apply (Term.UOp UserOp.__eoo_neg_2)
                (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                  (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                    (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                  (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))))))
          (Term.Boolean false)) := by
  intros; simp only [__bv_mk_intblast_step]

/-- The catch-all arm of `__bv_mk_intblast_step`. -/
theorem bv_mk_intblast_step_other_eq :
    ∀ (x : Term),
    (x = Term.Stuck → False) →
      (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.eq) a1) a2 → False) →
        (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvult) a1) a2 → False) →
          (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) a1) a2 → False) →
            (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) a1) a2 → False) →
              (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) a1) a2 → False) →
                (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) a1) a2 → False) →
                  (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) a1) a2 → False) →
                    (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) a1) a2 → False) →
                      (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) a1) a2 → False) →
                        __bv_mk_intblast_step x = __bv_mk_intblast_step_non_bv x := by
  intros; simp only [__bv_mk_intblast_step]

/-! ## `__bv_mk_intblast_step_add` -/

/-- The arm for an element of the list of `__bv_mk_intblast_step_add`. -/
theorem bv_mk_intblast_step_add_cons_eq :
    ∀ (x a1 a2 : Term),
    (x = Term.Stuck → False) →
      __bv_mk_intblast_step_add (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a1) a2) x =
        __bv_mk_intblast_step_add a2
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.mod_total)
              (__eo_mk_apply (Term.Apply (Term.UOp UserOp.plus) x)
                (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a1)) (Term.Numeral 0))))
            (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
              (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1))))) := by
  intros; simp only [__bv_mk_intblast_step_add]

/-- The arm for the end of the list of `__bv_mk_intblast_step_add`. -/
theorem bv_mk_intblast_step_add_nil_eq :
    ∀ (x x_1 : Term),
    (x = Term.Stuck → False) →
      (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a1) a2 → False) →
        (x_1 = Term.Stuck → False) → __bv_mk_intblast_step_add x x_1 = __eo_requires (__eo_to_z x) (Term.Numeral 0) x_1 := by
  intros; simp only [__bv_mk_intblast_step_add]

/-! ## `__bv_mk_intblast_step_mul` -/

/-- The arm for an element of the list of `__bv_mk_intblast_step_mul`. -/
theorem bv_mk_intblast_step_mul_cons_eq :
    ∀ (x a1 a2 : Term),
    (x = Term.Stuck → False) →
      __bv_mk_intblast_step_mul (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a1) a2) x =
        __bv_mk_intblast_step_mul a2
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.mod_total)
              (__eo_mk_apply (Term.Apply (Term.UOp UserOp.mult) x)
                (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult) (__bv_mk_intblast_step_term a1)) (Term.Numeral 1))))
            (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
              (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1))))) := by
  intros; simp only [__bv_mk_intblast_step_mul]

/-- The arm for the end of the list of `__bv_mk_intblast_step_mul`. -/
theorem bv_mk_intblast_step_mul_nil_eq :
    ∀ (x x_1 : Term),
    (x = Term.Stuck → False) →
      (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a1) a2 → False) →
        (x_1 = Term.Stuck → False) → __bv_mk_intblast_step_mul x x_1 = __eo_requires (__eo_to_z x) (Term.Numeral 1) x_1 := by
  intros; simp only [__bv_mk_intblast_step_mul]

/-! ## `__bv_mk_intblast_step_concat` -/

/-- The arm for the end of the list of `__bv_mk_intblast_step_concat`. -/
theorem bv_mk_intblast_step_concat_nil_eq :
    ∀ (x : Term),
    (x = Term.Stuck → False) → __bv_mk_intblast_step_concat x (Term.Binary 0 0) = x := by
  intros; simp only [__bv_mk_intblast_step_concat]

/-- The arm for an element of the list of `__bv_mk_intblast_step_concat`. -/
theorem bv_mk_intblast_step_concat_cons_eq :
    ∀ (x a1 a2 : Term),
    (x = Term.Stuck → False) →
      __bv_mk_intblast_step_concat x (Term.Apply (Term.Apply (Term.UOp UserOp.concat) a1) a2) =
        __bv_mk_intblast_step_concat
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.plus)
              (__eo_mk_apply (Term.Apply (Term.UOp UserOp.mult) x)
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.mult)
                    (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                      (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                        (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                      (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))
                  (Term.Numeral 1))))
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a1)) (Term.Numeral 0)))
          a2 := by
  intros; simp only [__bv_mk_intblast_step_concat]

/-! ## `__bv_mk_intblast_step_bitwise` -/

/-- The arm for an element of the list of `__bv_mk_intblast_step_bitwise`. -/
theorem bv_mk_intblast_step_bitwise_cons_eq :
    ∀ (x x_1 __eo_lv_bf_2 a1 a2 : Term),
    (x = Term.Stuck → False) →
      (x_1 = Term.Stuck → False) →
        __bv_mk_intblast_step_bitwise x (Term.Apply (Term.Apply __eo_lv_bf_2 a1) a2) x_1 =
          __eo_ite (__eo_eq x __eo_lv_bf_2)
            (__bv_mk_intblast_step_bitwise x a2
              (__bv_intblast_apply_binary x x_1 (__bv_mk_intblast_step_term a1) (__bv_bitwidth (__eo_typeof a1))))
            (__eo_l_1___bv_mk_intblast_step_bitwise x (Term.Apply (Term.Apply __eo_lv_bf_2 a1) a2) x_1) := by
  intros; simp only [__bv_mk_intblast_step_bitwise]

/-! ## `__bv_mk_intblast_step_non_bv` -/

/-- The arm for `ubv_to_int` of `__bv_mk_intblast_step_non_bv`. -/
theorem bv_mk_intblast_step_non_bv_ubv_to_int_eq :
    ∀ (a : Term),
    __bv_mk_intblast_step_non_bv (Term.Apply (Term.UOp UserOp.ubv_to_int) a) = __bv_mk_intblast_step_term a := by
  intros; simp only [__bv_mk_intblast_step_non_bv]

/-- The arm for `purify` of `__bv_mk_intblast_step_non_bv`. -/
theorem bv_mk_intblast_step_non_bv_purify_eq :
    ∀ (t : Term),
    __bv_mk_intblast_step_non_bv (Term.Apply (Term.UOp UserOp._at_purify) t) = Term.Apply (Term.UOp UserOp._at_purify) t := by
  intros; simp only [__bv_mk_intblast_step_non_bv]

/-! ## `__bv_mk_intblast_step_term` -/

/-- The arm for `bvnot` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvnot_eq :
    ∀ (a1 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.UOp UserOp.bvnot) a1) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.neg)
          (__eo_add
            (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
              (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
              (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1))))
            (Term.Numeral (-1))))
        (__bv_mk_intblast_step_term a1) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `extract` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_extract_eq :
    ∀ (u l a1 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.UOp2 UserOp2.extract u l) a1) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.mod_total)
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.div_total) (__bv_mk_intblast_step_term a1))
            (__eo_ite (__eo_is_z l) (__eo_ite (__eo_is_neg l) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) l))
              (Term.Apply (Term.UOp UserOp.int_pow2) l))))
        (__eo_ite (__eo_is_z (__eo_add (__eo_add u (__eo_neg l)) (Term.Numeral 1)))
          (__eo_ite (__eo_is_neg (__eo_add (__eo_add u (__eo_neg l)) (Term.Numeral 1))) (Term.Numeral 0)
            (__eo_pow (Term.Numeral 2) (__eo_add (__eo_add u (__eo_neg l)) (Term.Numeral 1))))
          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__eo_add (__eo_add u (__eo_neg l)) (Term.Numeral 1)))) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `concat` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_concat_eq :
    ∀ (a1 a3 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.concat) a1) a3) =
      __bv_mk_intblast_step_concat (__bv_mk_intblast_step_term a1) a3 := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvor` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvor_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) a1) a2) =
      __bv_mk_intblast_step_bitwise (Term.UOp UserOp.bvor) a2 (__bv_mk_intblast_step_term a1) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvxor` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvxor_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) a1) a2) =
      __bv_mk_intblast_step_bitwise (Term.UOp UserOp.bvxor) a2 (__bv_mk_intblast_step_term a1) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvand` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvand_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) a1) a2) =
      __bv_mk_intblast_step_bitwise (Term.UOp UserOp.bvand) a2 (__bv_mk_intblast_step_term a1) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvshl` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvshl_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) a1) a2) =
      __bv_intblast_shift (__bv_mk_intblast_step_term a1) (__bv_mk_intblast_step_term a2) (Term.Boolean true)
        (__bv_bitwidth (__eo_typeof a1)) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvlshr` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvlshr_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) a1) a2) =
      __bv_intblast_shift (__bv_mk_intblast_step_term a1) (__bv_mk_intblast_step_term a2) (Term.Boolean false)
        (__bv_bitwidth (__eo_typeof a1)) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvashr` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvashr_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.ite)
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
              (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                  (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                  (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
          (__bv_intblast_shift (__bv_mk_intblast_step_term a1) (__bv_mk_intblast_step_term a2) (Term.Boolean false)
            (__bv_bitwidth (__eo_typeof a1))))
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.neg)
            (__eo_add
              (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                  (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1))))
              (Term.Numeral (-1))))
          (__bv_intblast_shift
            (__eo_mk_apply
              (__eo_mk_apply (Term.UOp UserOp.neg)
                (__eo_add
                  (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                    (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                      (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                    (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1))))
                  (Term.Numeral (-1))))
              (__bv_mk_intblast_step_term a1))
            (__bv_mk_intblast_step_term a2) (Term.Boolean false) (__bv_bitwidth (__eo_typeof a1)))) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvite` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvite_eq :
    ∀ (ac a1 a4 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) ac) a1) a4) =
      __eo_mk_apply
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.ite)
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term ac)) (Term.Numeral 1)))
          (__bv_mk_intblast_step_term a1))
        (__bv_mk_intblast_step_term a4) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvcomp` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvcomp_eq :
    ∀ (a1 a4 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) a1) a4) =
      __eo_mk_apply
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.ite)
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term a1))
              (__bv_mk_intblast_step_term a4)))
          (Term.Numeral 1))
        (Term.Numeral 0) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `sign_extend` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_sign_extend_eq :
    ∀ (u a1 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.UOp1 UserOp1.sign_extend u) a1) =
      __eo_ite (__eo_or (__eo_eq u (Term.Numeral 0)) (__eo_eq (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral 0)))
        (__bv_mk_intblast_step_term a1)
        (__eo_mk_apply
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.ite)
              (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a1))
                (__eo_ite (__eo_is_z (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1))))
                  (__eo_ite (__eo_is_neg (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))) (Term.Numeral 0)
                    (__eo_pow (Term.Numeral 2) (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))
                  (__eo_mk_apply (Term.UOp UserOp.int_pow2)
                    (__eo_add (__bv_bitwidth (__eo_typeof a1)) (Term.Numeral (-1)))))))
            (__bv_mk_intblast_step_term a1))
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.plus)
              (__eo_mk_apply
                (__eo_mk_apply (Term.UOp UserOp.mult)
                  (__eo_add
                    (__eo_ite (__eo_is_z u) (__eo_ite (__eo_is_neg u) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) u))
                      (Term.Apply (Term.UOp UserOp.int_pow2) u))
                    (Term.Numeral (-1))))
                (__eo_mk_apply
                  (__eo_mk_apply (Term.UOp UserOp.mult)
                    (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                      (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                        (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                      (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))
                  (Term.Numeral 1))))
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a1)) (Term.Numeral 0)))) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvadd` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvadd_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a1) a2) =
      __bv_mk_intblast_step_add a2 (__bv_mk_intblast_step_term a1) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvmul` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvmul_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a1) a2) =
      __bv_mk_intblast_step_mul a2 (__bv_mk_intblast_step_term a1) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvudiv` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvudiv_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.ite)
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term a2)) (Term.Numeral 0)))
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.neg)
              (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                  (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))))
            (Term.Numeral 1)))
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.div_total) (__bv_mk_intblast_step_term a1))
          (__bv_mk_intblast_step_term a2)) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvurem` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvurem_eq :
    ∀ (a1 a2 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) a1) a2) =
      __eo_mk_apply
        (__eo_mk_apply
          (__eo_mk_apply (Term.UOp UserOp.ite)
            (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term a2)) (Term.Numeral 0)))
          (__bv_mk_intblast_step_term a1))
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mod_total) (__bv_mk_intblast_step_term a1))
          (__bv_mk_intblast_step_term a2)) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `bvneg` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_bvneg_eq :
    ∀ (a1 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.UOp UserOp.bvneg) a1) =
      __eo_mk_apply
        (__eo_mk_apply (Term.UOp UserOp.mod_total)
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.plus)
              (__eo_mk_apply
                (__eo_mk_apply (Term.UOp UserOp.neg)
                  (__eo_add
                    (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
                      (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
                        (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
                      (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1))))
                    (Term.Numeral (-1))))
                (__bv_mk_intblast_step_term a1)))
            (Term.Apply (Term.Apply (Term.UOp UserOp.plus) (Term.Numeral 1)) (Term.Numeral 0))))
        (__eo_ite (__eo_is_z (__bv_bitwidth (__eo_typeof a1)))
          (__eo_ite (__eo_is_neg (__bv_bitwidth (__eo_typeof a1))) (Term.Numeral 0)
            (__eo_pow (Term.Numeral 2) (__bv_bitwidth (__eo_typeof a1))))
          (__eo_mk_apply (Term.UOp UserOp.int_pow2) (__bv_bitwidth (__eo_typeof a1)))) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `ite` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_ite_eq :
    ∀ (c a1 a4 : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a1) a4) =
      __eo_mk_apply
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.ite) (__bv_mk_intblast_step c)) (__bv_mk_intblast_step_term a1))
        (__bv_mk_intblast_step_term a4) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The arm for `int_to_bv` of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_int_to_bv_eq :
    ∀ (u i : Term),
    __bv_mk_intblast_step_term (Term.Apply (Term.UOp1 UserOp1.int_to_bv u) i) =
      __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mod_total) (__bv_mk_intblast_step_non_bv i))
        (__eo_ite (__eo_is_z u) (__eo_ite (__eo_is_neg u) (Term.Numeral 0) (__eo_pow (Term.Numeral 2) u))
          (Term.Apply (Term.UOp UserOp.int_pow2) u)) := by
  intros; simp only [__bv_mk_intblast_step_term]

/-- The catch-all arm of `__bv_mk_intblast_step_term`. -/
theorem bv_mk_intblast_step_term_other_eq :
    ∀ (x : Term),
    (x = Term.Stuck → False) →
      (∀ (a1 : Term), x = Term.Apply (Term.UOp UserOp.bvnot) a1 → False) →
        (∀ (u l a1 : Term), x = Term.Apply (Term.UOp2 UserOp2.extract u l) a1 → False) →
          (∀ (a1 a3 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.concat) a1) a3 → False) →
            (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvor) a1) a2 → False) →
              (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) a1) a2 → False) →
                (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvand) a1) a2 → False) →
                  (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) a1) a2 → False) →
                    (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) a1) a2 → False) →
                      (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) a1) a2 → False) →
                        (∀ (ac a1 a4 : Term),
                            x = Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) ac) a1) a4 → False) →
                          (∀ (a1 a4 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) a1) a4 → False) →
                            (∀ (u a1 : Term), x = Term.Apply (Term.UOp1 UserOp1.sign_extend u) a1 → False) →
                              (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a1) a2 → False) →
                                (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a1) a2 → False) →
                                  (∀ (a1 a2 : Term), x = Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) a1) a2 → False) →
                                    (∀ (a1 a2 : Term),
                                        x = Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) a1) a2 → False) →
                                      (∀ (a1 : Term), x = Term.Apply (Term.UOp UserOp.bvneg) a1 → False) →
                                        (∀ (c a1 a4 : Term),
                                            x = Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a1) a4 →
                                              False) →
                                          (∀ (u i : Term), x = Term.Apply (Term.UOp1 UserOp1.int_to_bv u) i → False) →
                                            __bv_mk_intblast_step_term x =
                                              __eo_ite (__eo_is_bin x) (__eo_to_z x)
                                                (__eo_requires (__eo_is_var x) (Term.Boolean false)
                                                  (Term.Apply (Term.UOp UserOp._at_purify)
                                                    (Term.Apply (Term.UOp UserOp.ubv_to_int) x))) := by
  intros; simp only [__bv_mk_intblast_step_term]

end BvIntblastSupport
