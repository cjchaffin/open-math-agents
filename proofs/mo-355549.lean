import OMAStatements.S_mo_355549

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hh x
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hh.intervalIntegrable _ _)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).hasDerivAt.neg
