import OMAStatements.S_mo_87548

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  exact fun n => BinaryTree.treesOfNumNodesEq_card_eq_catalan n
