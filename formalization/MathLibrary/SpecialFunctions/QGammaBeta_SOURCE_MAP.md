# q-Gamma 实值构造及 Jackson Beta 精确恒等式

- 《特殊函数》77.1 和 77.4 的三个原文对象：q-Gamma 乘积实际收敛/正性/移位，q-Gamma 的归一化及递推（含整数 q-factorial），Jackson Beta 级数的有限性与 Gamma 比值及对称性。十个对应声明、来源区间、Git 修订和哈希、稳定锚见 [来源索引](../../source-anchors/book-special-functions/q-gamma-beta.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/06-q-gamma-beta.md) 固定 $0<q<1$、实变量 $x,y>0$。定义真实无限乘积、真实 q-Gamma 比值与几何格点的原始 Jackson 求和项。以实数对数可和、指数与积恒等式证明正性与移位，再用正实幂运算得到准确递推和整数值。
- Jackson Beta 的核验证明复用 **已形式化的一般无限 q-二项式**，明确从复数版本转成实数版本，参数恰为 $a=q^y,z=q^x$ 且 $0<z<1$。真实的原始节点项 $q^k(q^k)^{x-1}P_q(k+1)/P_q(k+y)$ 被化为 q-binomial 的同一非负可求和级数乘常数，再用真实乘积移位和实幂恒等式得到比值。分母正性一直保持，未预设待证 Beta 公式。
- Mathlib 已有普通 Gamma、Bohr–Mollerup、Euler Beta 积分及通用无限积/和性质，本地未检得真实 q-Gamma 与 Jackson Beta 的直接对应定理，通用分析结论直接复用。
- **边界**：只处理实 $0<q<1,x,y>0$。此前独立证明的 q-Gamma 唯一性不重复计入；本批并未证明严格对数凸性、对数二阶导公式、一般 Jackson 积分理论、q→1 经典极限或整章。原教材和题解未改。
- 真实的固定 Lean、Mathlib 局部验证：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.QGammaBeta
  python3 verify_sources.py --index source-anchors/book-special-functions/q-gamma-beta.jsonl
  ```

  十个对应声明仅依赖标准核公理 `propext`、`Classical.choice`、`Quot.sound`。孤立 Math Workspace 捕获语义审阅后复验，不修改共享入口或其他代理审阅状态。
