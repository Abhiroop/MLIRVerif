import FormalSemantics.Passes.SelectToNot

/-!
# The optimiser

Every pass, in order.
-/

namespace TileIR

def opt : Pass := selectToNot

theorem opt_correct : opt.Correct := selectToNot_correct

end TileIR
