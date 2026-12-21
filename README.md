# Math Library

[English](README.en.md)

Math Library 尝试将现有数学知识按学科与先修关系分类整理成册，逐步建成一座数学图书馆。
书系从本科数学基础出发，延伸至研究生数学、现代研究专题及数学在科学和工程中的应用。

书系参照 MSC 2020 数学主题分类检视学科覆盖，依据各分支的概念、定理和先修关系组织
教材及阅读顺序。选题、取舍、判断和最终修订由我负责。AI 参与资料查阅、推导、写作和校验。

每本教材独立维护正文、图版、习题与题解、参考资料和修订记录。重要结论给出明确的
假设、证明、推导或外部输入来源。内容会随着理解加深和发现的问题持续修订。

维护者：[glenzli](https://github.com/glenzli)。

## 书架

完整书目见 [books/](books/)。书系的范围、分类与当前进展见[现代数学总纲](books/MODERN_MATHEMATICS_MASTER_PLAN.md)、
[MSC 2020 一级覆盖](books/MSC2020_COVERAGE_MATRIX.md)、[二级覆盖](books/MSC2020_LEVEL2_COVERAGE.md)
和[写作进度](books/MATHEMATICS_EXPANSION_PROGRESS.md)。以下列出部分主要教材。当前稿本以中文为主，
已有英文版的教材附有对应入口。

### 专题教材

- [范畴论：从普通范畴到 ∞-范畴](books/category-theory/) · [英文版](books/category-theory/locales/en/)
  从 Yoneda 引理、极限和伴随讲到拟范畴，并设稳定同伦、几何和逻辑专题，附 907 道习题及题解。

- [凝聚数学讲义](books/condensed-mathematics/) · [英文版](books/condensed-mathematics/locales/en/)
  四卷中英双语教材，从凝聚集合、投射分解与 solid 张量讲到解析环、liquid 空间和复几何。
  附 175 道正文题、324 道编号附录题及题解。

- [算术张量几何](books/arithmetic-tensor-geometry/)　从张量渐近谱、欧氏几何代价和双误差定理讲到数域传递、阿代尔比较、周期轨道与谱高度。

### 数学基础教材

五本基础教材共 71 章，附 224 道习题及逐题解答。

- [点集拓扑](books/point-set-topology/README.md)　从度量、开集和商空间到紧空间、profinite 重建、Stone 对偶与 Gleason 投射覆盖。
- [抽象代数](books/abstract-algebra/README.md)　从群、环、域到 Galois 对应、模的张量与局部化、完备化和群表示。
- [同调代数](books/homological-algebra/README.md)　从正合列与链同伦到 Ext、Tor、谱序列、导出范畴与导出逆极限。
- [层论与层上同调](books/sheaf-theory/README.md)　从限制与粘合到 Čech 比较、Leray 谱序列、射影直线的上同调、站点与下降。
- [代数拓扑与同伦论](books/algebraic-topology/README.md)　从基本群、覆盖空间和同调计算到同伦纤维列、单纯集与稳定化。

这五本与《范畴论》《凝聚数学讲义》之间的先修关系、证明范围与后续缺口见[系列写作与闭包方案](books/MATHEMATICS_FOUNDATIONS_PLAN.md)。

### 数学教材扩展（阶段稿）

新增教材由本科起点逐步扩展至研究生基础与近年研究。当前可读章节和答案见各册目录。

- [数学分析](books/mathematical-analysis/README.md)
- [线性代数](books/linear-algebra/README.md)
- [概率论与数理统计](books/probability-and-statistics/README.md)
- [组合数学与图论](books/combinatorics-and-graph-theory/README.md)
- [微分方程与科学计算](books/differential-equations-and-computation/README.md)
- [微分流形与黎曼几何](books/differential-geometry/README.md)
- [交换代数与代数几何](books/commutative-algebra-and-algebraic-geometry/README.md)
- [优化与变分方法](books/optimization-and-variational-methods/README.md)
- [形式化数学与可检查证明](books/formal-mathematics/README.md)
- [Langlands 纲领入门](books/langlands-program/README.md)
- [测度与积分](books/measure-and-integration/README.md)
- [复分析](books/complex-analysis/README.md)
- [数学逻辑与集合论](books/logic-and-set-theory/README.md)
- [数值分析与误差理论](books/numerical-analysis/README.md)
- [经典数论](books/classical-number-theory/README.md)
- [经典力学的数学基础](books/classical-mechanics/README.md)
- [泛函分析](books/functional-analysis/README.md)
- [动力系统与遍历理论](books/dynamical-systems/README.md)
- [信息论的数学基础](books/information-theory/README.md)
- [序理论与格](books/ordered-sets-and-lattices/README.md)
- [李群与李代数](books/lie-groups-and-algebras/README.md)
- [偏微分方程](books/partial-differential-equations/README.md)
- [Fourier 分析与调和分析](books/fourier-and-harmonic-analysis/README.md)
- [凸几何与离散几何](books/convex-and-discrete-geometry/README.md)
- [通用代数](books/universal-algebra/README.md)
- [逼近论](books/approximation-theory/README.md)
- [特殊函数](books/special-functions/README.md)
- [控制理论的数学基础](books/mathematical-control/README.md)
- [K 理论](books/k-theory/README.md)
- [仿射与射影几何](books/affine-and-projective-geometry/README.md)
- [量子理论的数学基础](books/mathematics-of-quantum-theory/README.md)
- [博弈论的数学基础](books/mathematical-game-theory/README.md)
- [多复变函数与复几何入门](books/several-complex-variables/README.md)
- [积分变换与积分方程](books/integral-transforms-and-equations/README.md)
- [流体力学的数学基础](books/mathematical-fluid-dynamics/README.md)
- [统计力学的数学基础](books/mathematical-statistical-mechanics/README.md)
- [差分方程与泛函方程](books/difference-and-functional-equations/README.md)
- [计算机科学的数学基础](books/mathematical-computer-science/README.md)
- [弹性与连续固体力学的数学基础](books/mathematical-elasticity/README.md)
- [数学光学与波动](books/mathematical-optics/README.md)
- [热力学的数学基础](books/mathematical-thermodynamics/README.md)
- [相对论的几何基础](books/mathematical-relativity/README.md)
- [运筹学的数学基础](books/mathematical-operations-research/README.md)
- [生命科学的数学模型](books/mathematical-biology/README.md)
- [结合代数](books/associative-algebras/README.md)
- [天体力学的数学基础](books/mathematical-celestial-mechanics/README.md)
- [地球系统的数学模型](books/mathematical-geophysical-models/README.md)
- [数学教学、学习与证明](books/mathematics-teaching-and-proof/README.md)

## 阅读与修订

从各书的 README 进入目录，或用各书的 `book.json` 在 Markdown Book 中阅读。参考资料、
符号和审校记录随书维护。教材写作约束见
[books/SKILL.md](books/SKILL.md)。

使用 Python 3 和 Git 运行以下命令，执行仓库的检查。

```bash
make check
```

## 许可

本仓库采用 **[知识共享署名—非商业性使用—禁止演绎 4.0 国际许可协议
（CC BY-NC-ND 4.0）](LICENSE)**。

请以 **glenzli，《相应书名》，Math Library** 署名，并附本仓库或相应书籍的链接。
引用的外部资料及另有权利说明的素材遵循各自的许可。
