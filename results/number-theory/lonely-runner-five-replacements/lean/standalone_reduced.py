from pathlib import Path
src = Path(__file__).resolve().parent
def between(name, start, end):
    s = (src / (name + '.lean')).read_text()
    i = s.index(start)
    return s[i:s.index(end,i)].strip()
parts = [
    'namespace OSP.LonelyRunner',
    between('LonelyRunnerCover','def badTime','def goodTime'),
    between('LonelyRunnerCover','def original','/-- The exact input'),
    between('LonelyRunnerCover','def survivors','/-- Passing one reduced'),
    between('PackedProof','def clearMask','theorem clearBit'),
    between('PackedProof','def searchPacked','def coversBits'),
    between('PackedInput','def rowFor','theorem no_cover'),
    between('PackedInput','private def pushBit','@[simp]'),
    between('PackedInput','def encodeMask','theorem test_encode'),
    between('PackedInput','def allowedCode','theorem packed_input_sufficient'),
    between('PackedInput','def memoRows','def lookupRow'),
    between('Concrete','def witnessTimes','theorem sublistsThrough_complete'),
    between('PackedLeaf','def searchFast','theorem clear_eq_zero'),
    between('Reduced','def prefixTimes','theorem prefixTimes_subset'),
    between('Reduced','def runPacked','theorem runPacked_no_cover'),
    between('Reduced','def checkReduced','theorem checkReduced_no_cover'),
    'end OSP.LonelyRunner',
    '''def main : IO Unit := do
      let all := (OSP.LonelyRunner.sublistsThrough OSP.LonelyRunner.original 5).toArray
      IO.println s!"Number of masks: {all.size}"
      (← IO.getStdout).flush
      for i in [:all.size] do
        unless OSP.LonelyRunner.checkReduced all[i]! do
          throw <| IO.userError s!"Failed mask: {all[i]!}"
        if i % 250 == 0 then
          IO.println s!"Verified mask {i}"
          (← IO.getStdout).flush
      IO.println "All masks rejected."
    '''
]
(src/'StandaloneReduced.lean').write_text('\n\n'.join(parts))
