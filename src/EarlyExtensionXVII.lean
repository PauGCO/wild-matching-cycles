import FifteenXVI
import FourthXVII
set_option autoImplicit false
namespace WildCycles.Finish
/-- The complete local extension statement from Note XV, even at zero width. -/
theorem extension : LocalExtension := by
  apply reduceLocal.mpr
  intro n m k d D g w u N W pos le G C pair top x hx peak qc no
  obtain ⟨_,_,_,_,_,_,_,o⟩ := prepareQ W pair top hx peak no qc pos
  exact o.unrestricted W no le

end WildCycles.Finish
