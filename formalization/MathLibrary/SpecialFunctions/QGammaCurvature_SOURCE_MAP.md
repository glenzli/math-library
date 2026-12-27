# q-Gamma 对数的逐项微分与严格凸性

- 《特殊函数》77.1 的两个独立原文对象：实际 q-Gamma 对数级数、首两次逐项微分的一致绝对收敛控制；以及真实二阶导公式、严格正曲率和严格对数凸性。精确来源区间、Git 修订、哈希、稳定锚和十个对应 Lean 声明见 [来源索引](../../source-anchors/book-special-functions/q-gamma-curvature.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/07-q-gamma-curvature.md) 保持实 $0<q<1$ 和 $x>0$；沿用已形式化并证明正的实际 qGammaReal/qGammaProduct 定义。验证各对数项的一阶与二阶**真实**导数，并对任意 $a>0$ 的射线 $x>a$，以显式几何可求和的主控分别控制三个级数（较原文紧区间结论更强）。证明实际乘积取对数所得的展开，并两次调用 Mathlib 的开放连通集逐项微分定理，使用局部函数相等将导数识别为真实 q-Gamma 对数的导数。最终通过正项级数严格正及标准凸性定理得 StrictConvexOn，不是仅证明有限乘积近似或假设可微。
- Mathlib 已有通用实幂/对数微分、可求和导数一致控制、正二阶导严格凸性，以及普通 Gamma 的 Bohr–Mollerup 定理，未检得 q-Gamma 的此真实二阶导对应；相关经典工具直接使用。
- **边界**：本批只处理实际 q-Gamma 的实正轴曲率对象；不重复计入既有归一化、正性、唯一性、Jackson Beta；不声称 q→1 经典极限或整章形式化。原教材及题解未修改，旧模块及共享入口亦未修改。
- 真实固定 Lean 与 Mathlib 的局部验证：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.QGammaCurvature
  python3 verify_sources.py --index source-anchors/book-special-functions/q-gamma-curvature.jsonl
  ```

  十个对应声明均只依赖 Lean 标准核公理 `propext`、`Classical.choice`、`Quot.sound`；Math Workspace 在隔离快照捕获语义锚后复验。
