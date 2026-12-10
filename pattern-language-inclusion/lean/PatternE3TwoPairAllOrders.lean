import PatternE3TwoPairFinite
namespace E3TwoPairFinite
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
theorem all_orders_gap0 (p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 0):=by
  fin_cases p <;> fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,16,32,2015,64,1919,1791,1535,1023,1291] [1,2,1396,1691,28,16,56,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,16,32,2015,64,1919,1791,1535,1023,533] [1,2,1285,1770,28,16,56,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,16,32,2015,64,1919,1791,1535,1023,184] [1,2,1979,1108,28,16,56,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,16,32,64,1983,1919,1791,1535,1023] [1,2,4,1983,104,112,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,16,32,64,1983,1919,1791,1535,1023] [1,2,4,1983,104,112,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,16,32,64,1983,1919,1791,1535,1023] [1,2,4,1983,104,112,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,32,64,1919,1791,1535,1622] [1,2,4,8,1465,1417,1513,128,256,512,1023] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,32,64,1919,1791,1535,234] [1,2,4,8,1274,1226,1194,128,256,512,1023] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,32,64,1919,1791,1535,1415] [1,2,4,8,1640,1624,1592,128,256,512,1023] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1791,1535,1023] [1,2,4,8,32,112,176,2015,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1791,1535,1023] [1,2,4,8,32,112,176,2015,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1791,1535,1023] [1,2,4,8,32,112,176,2015,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1535,1023,883] [1,2,4,8,32,112,176,1548,1491,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1535,1023,819] [1,2,4,8,32,112,176,1724,1379,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 2047 [2046,2045,2043,2039,16,2031,32,64,1535,1023,1770] [1,2,4,8,32,112,176,2042,1061,256,512] (by decide)
end E3TwoPairFinite
