# Approximation theory — Ch.77 weighted normalized layer counts and generating series

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 42–54 only.

- 42–54 theorem h-a1bd9b25247b415f: 真实加权层归一化节点计数b为实际加权成本等于q的全部最小多层之未加权2^{−|j|_1}节点数之和，生成函数为乘积几何式和有理式。 依赖真实最小节点集rH及其互斥张量积、整数iCost与iExact；实际加权层互斥且按q≤L并成真实公共网格。每层真实张量节点数为各rHn乘积，归一因子是未加权坐标层总和而非q；真实pHNorm零层1、正层1/2，非负。Mathlib真实幂级数expand将坐标因子展开到加权倍数，利用已验证finsupp反对角与实际加权层号的双射，全部非整除项真零、其他项为实际归一计数乘积，正式幂级数逐项等于真实b。通过代数同态与分母真实非零常数项的逆元消去，得原文两个生成函数表达式。仅覆盖L42–54，不扩展后续极点及渐近。
