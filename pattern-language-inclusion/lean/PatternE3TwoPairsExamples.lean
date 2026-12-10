import PatternE3ShortMatcher
namespace E3TwoPairsExamples
open PatlangInclusionDepth
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
def q0:List (Sym Bool):=[.var 3,.var 4,.var 0,.var 0,.var 1,.var 1,.const false,.var 5,.var 6]
theorem original0:E3AllLengths.bound q0:=E3ShortMatcher.proven _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1535,1023,883] [1,2,4,8,32,112,176,1548,1491,256,512] (by decide)
def q1:List (Sym Bool):=[.var 3,.var 4,.var 0,.var 5,.var 6,.var 1,.var 7,.const false,.var 8,.var 0,.var 9,.var 1,.var 10,.var 11]
theorem original1:E3AllLengths.bound q1:=E3ShortMatcher.proven _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,48136,46937,64779] [1,2,4,8,16,32,64,18726,43011,51538,128,256,512,1024,2048,4096] (by decide)
def q2:List (Sym Bool):=[.var 3,.var 4,.const false,.var 5,.var 6,.var 0,.var 7,.var 8,.var 1,.var 9,.var 10,.var 1,.var 11,.var 12,.var 0,.var 13,.var 14]
theorem original2:E3AllLengths.bound q2:=E3ShortMatcher.proven _ (by decide) 524287 [524286,524285,524255,524223,524159,524031,523775,523263,522239,520191,516095,507903,491519,458751,393215,262143,502709,510028,293091] [1,2,490653,68234,132855,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] (by decide)
end E3TwoPairsExamples
