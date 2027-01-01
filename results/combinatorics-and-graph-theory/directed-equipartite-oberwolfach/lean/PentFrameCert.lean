import PentFrameCV
import PentFramePeriod
import PentFrameCover
import Five
open Function
namespace Oberwolfach.PentFrame
def design : Design V I 5 E S := certDesign next lookup hclosed hvalid hperiod
  (fun i x hx=>least_five (hperiod i x hx) (by intro h; have H:=hvalid i x hx; rw [h] at H; exact H rfl))
  hinv hhit
end Oberwolfach.PentFrame
