import AntitheticOmega

/-! Run `lake env lean AxiomsCheck.lean`.  Every result below should list only
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`). -/

#print axioms Antithetic.omega_dichotomy
#print axioms Antithetic.omega_eq_singleton
#print axioms Antithetic.caseI
#print axioms Antithetic.caseII
#print axioms Antithetic.corollaryS
#print axioms Antithetic.lemmaS
#print axioms Antithetic.cone_estimate
#print axioms Antithetic.no_three_dim
#print axioms Antithetic.smS_alt
#print axioms Antithetic.sMinus_D
#print axioms Antithetic.secant_pattern
#print axioms Antithetic.cyclic_form
#print axioms Antithetic.eq_eqm_of_F_eq_zero
