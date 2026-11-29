; Run with z3 test/DSL/RadiansRange.smt2. Each check must return unsat.
; These are the stored twoPi and fourPi constants and the binary64 operations
; used by DSL.Core. RNE is IEEE round-to-nearest, ties-to-even.
(set-logic QF_FP)
(define-sort F () (_ FloatingPoint 11 53))
(define-fun upper () F ((_ to_fp 11 53) #x401921fb54442d18))
(define-fun period () F ((_ to_fp 11 53) #x402921fb54442d18))
(define-fun inBounds ((x F)) Bool (and (fp.leq (fp.neg upper) x) (fp.lt x upper)))
(define-fun withinOnePeriod ((x F)) Bool (and (fp.leq (fp.neg period) x) (fp.leq x period)))
(declare-const x F)
(declare-const y F)

; Addition, subtraction and negation of valid operands stay in the range
; admitted by the one-period reducer, including after IEEE rounding.
(push)
(assert (inBounds x))
(assert (inBounds y))
(assert (not (withinOnePeriod (fp.add RNE x y))))
(check-sat)
(pop)
(push)
(assert (inBounds x))
(assert (inBounds y))
(assert (not (withinOnePeriod (fp.sub RNE x y))))
(check-sat)
(pop)
(push)
(assert (inBounds x))
(assert (not (withinOnePeriod (fp.neg x))))
(check-sat)
(pop)

; Every representable result in that range folds into the exact half-open
; interval. Together the four obligations cover the fast paths for all inputs.
(push)
(assert (withinOnePeriod x))
(assert (not (inBounds
  (ite (fp.geq x upper) (fp.sub RNE x period)
    (ite (fp.lt x (fp.neg upper)) (fp.add RNE x period) x)))))
(check-sat)
(pop)
