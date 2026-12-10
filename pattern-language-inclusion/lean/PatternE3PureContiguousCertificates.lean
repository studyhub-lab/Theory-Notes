import PatternE3WidthCertificate
import PatternE3GapTransport
namespace E3PureContiguous
open PatlangInclusionDepth E3FourCopies
def input (s:List Nat):List (PatlangInclusionDepth.Sym Bool):=L 2 (R 2 (s.map PatlangInclusionDepth.Sym.var))
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem word_00011:E3AllLengths.bound (input [0,0,0,1,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,1291,1156,95,1911,856,1362,2005,1689] [1118,1873,1509,1362,924,926,920,1679,1327,869,230] (by decide)
theorem word_00101:E3AllLengths.bound (input [0,0,1,0,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,1842,468,981,655,971,1318,1001,107] [767,1820,1625,1147,1438,1436,1434,208,771,719,836] (by decide)
theorem word_00110:E3AllLengths.bound (input [0,0,1,1,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,568,1096,1501,266,132,1199,299,295] [217,980,1894,358,667,665,671,1405,105,1015,370] (by decide)
theorem word_01001:E3AllLengths.bound (input [0,1,0,0,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,835,1082,283,1780,359,987,1872,1767] [1430,439,1867,1932,97,99,101,1765,909,1952,1608] (by decide)
theorem word_01010:E3AllLengths.bound (input [0,1,0,1,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,590,331,1853,448,1308,540,1634,720] [1423,268,560,1530,999,997,995,297,365,1738,1575] (by decide)
theorem word_01100:E3AllLengths.bound (input [0,1,1,0,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,1681,1837,208,1474,1977,1257,692,1718] [505,49,180,1770,1398,1396,1394,1362,790,658,1585] (by decide)
theorem word_10001:E3AllLengths.bound (input [1,0,0,0,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,417,1344,617,46,1313,1180,271,1055] [150,458,1443,1067,1556,1558,1552,1116,1216,655,1236] (by decide)
theorem word_10010:E3AllLengths.bound (input [1,0,0,1,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,296,297,323,1300,546,142,1433,163] [24,1961,1652,1951,1265,1267,1269,947,1941,1835,417] (by decide)
theorem word_10100:E3AllLengths.bound (input [1,0,1,0,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,1599,689,750,1689,670,1251,1420,344] [1143,396,607,1936,166,164,162,831,818,2044,1892] (by decide)
theorem word_11000:E3AllLengths.bound (input [1,1,0,0,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [2031,32,64,1324,1216,236,1581,1675,333,391,363] [1242,1469,1695,1369,1568,1570,1572,1472,1560,650,1492] (by decide)
theorem word_001122:E3AllLengths.bound (input [0,0,1,1,2,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,1291,1698,1156,3959,856,3410,3918,426] [1035,1771,3161,137,1333,1335,1329,1341,2909,4069,3089,1686] (by decide)
theorem word_001212:E3AllLengths.bound (input [0,0,1,2,1,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,1842,468,3119,3366,2455,3862,2155,1235] [1837,1784,739,1314,3966,3964,3962,3958,719,642,2521,3983] (by decide)
theorem word_001221:E3AllLengths.bound (input [0,0,1,2,2,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,568,1096,846,2314,132,299,2011,277] [433,4063,264,1237,1592,1594,1596,1584,2233,767,1265,1291] (by decide)
theorem word_010122:E3AllLengths.bound (input [0,1,0,1,2,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,2883,1082,283,3828,359,3815,1669,184] [2868,2421,2445,2058,193,195,197,201,2571,1837,412,3955] (by decide)
theorem word_010212:E3AllLengths.bound (input [0,1,0,2,1,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,2638,3901,448,1308,2588,825,2671,1158] [1323,276,3417,2281,313,315,317,305,373,3980,1093,2876] (by decide)
theorem word_010221:E3AllLengths.bound (input [0,1,0,2,2,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,1681,1837,1474,1977,1380,2740,307,1718] [3683,482,168,2833,1851,1849,1855,1843,3256,877,2605,463] (by decide)
theorem word_011022:E3AllLengths.bound (input [0,1,1,0,2,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,2465,617,2928,2094,3599,1313,2319,1044] [1421,3518,2526,122,1886,1884,1882,1878,1617,655,478,1176] (by decide)
theorem word_011202:E3AllLengths.bound (input [0,1,1,2,0,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,296,297,546,3942,491,2401,3481,2164] [48,300,2715,3687,3806,3804,3802,3798,3701,366,2153,669] (by decide)
theorem word_011220:E3AllLengths.bound (input [0,1,1,2,2,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,248,1599,2737,750,3737,3299,524,1189] [2782,4000,2214,2864,2862,2860,2858,2854,3375,3256,348,1580] (by decide)
theorem word_012012:E3AllLengths.bound (input [0,1,2,0,1,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,3264,2284,1934,3629,1675,2381,3982,1202] [1031,1696,874,1796,2806,2804,2802,2814,1581,2561,3754,1088] (by decide)
theorem word_012021:E3AllLengths.bound (input [0,1,2,0,2,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,2654,1953,1656,3127,3690,3495,1284,1587] [208,2720,1227,1454,1946,1944,1950,1938,648,49,1497,3194] (by decide)
theorem word_012102:E3AllLengths.bound (input [0,1,2,1,0,2]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,2833,3178,3230,178,2293,339,59,1716] [311,138,110,2646,4073,4075,4077,4065,3152,713,2733,4030] (by decide)
theorem word_012120:E3AllLengths.bound (input [0,1,2,1,2,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,2851,2488,1673,1230,3038,2945,1499,1761] [873,538,2609,2118,651,649,655,643,3923,2317,618,1855] (by decide)
theorem word_012201:E3AllLengths.bound (input [0,1,2,2,0,1]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,3778,1691,997,3476,3010,2231,1662,130] [2258,2056,4020,1410,840,842,844,832,447,1687,175,3428] (by decide)
theorem word_012210:E3AllLengths.bound (input [0,1,2,2,1,0]):=
 E3FixedWidthCompiler.certified _ (by decide) 16 [4079,32,64,128,167,2894,589,3035,3495,2525,1410,852] [3918,347,4070,3281,489,491,493,481,2614,3133,3941,1091] (by decide)
end E3PureContiguous