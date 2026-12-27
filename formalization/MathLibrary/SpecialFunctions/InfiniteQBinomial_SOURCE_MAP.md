# 一般无限 q-二项式、子圆盘绝对一致收敛与 Euler 第一级数

- 对应《特殊函数》76.3 三个原文对象：一般无限 q-二项式（包含实际乘积收敛与非零分母）、严格子圆盘一致绝对收敛、Euler 第一级数（一般公式取 $a=0$ 的直接推论）。精确区间、Git 修订、哈希、稳定锚和七个对应 Lean 声明见 [来源索引](../../source-anchors/book-special-functions/infinite-q-binomial.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/05-infinite-q-binomial.md) 与 Lean 保持 $0<q<1$ 为实数，$a$ 任意复数，$|z|<1$。从已形式化的有限 q-Pochhammer 积和 q-factorial 出发，证明系数递推且所有分母因子非零，以趋于 $R<1$ 的乘数控制任意闭子圆盘（不除以系数，涵盖终止级数）。由一致求和得到零处连续性和 $S(0)=1$，由逐项比较及有限迭代得所需移位。直接使用 Mathlib 无限积扰动收敛及非零定理，验证实际乘积的存在、单位圆盘的非零分母，再取极限得到商公式。辅助移位等式另核验，不另计独立原文对象。
- 本地 Mathlib 提供普通 Pochhammer、多项式及标准无穷和/积定理，但未发现一般无限 q-二项式或 Euler 第一级数的直接定理；以上通用结论均直接复用，不重复实现。
- **边界**：未断言在 $|z|\ge1$ 时一般级数收敛；未断言全纯性、经典极限、概率权重、三重积或整章形式化。原教材和题解均不修改。已独立形式化的 Euler 第二级数不重复计入。
- 固定 Lean 与 Mathlib 的局部验证：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.InfiniteQBinomial
  python3 verify_sources.py --index source-anchors/book-special-functions/infinite-q-binomial.jsonl
  ```

  七个来源对应声明和辅助移位定理仅依赖标准 Lean 核公理 `propext`、`Classical.choice`、`Quot.sound`。Math Workspace 在隔离快照捕获与复验，不修改共享聚合或其他代理的状态。
