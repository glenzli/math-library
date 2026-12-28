# 原始资料与证明范围

本书为独立撰写的中文教材，固定使用 OpenAI 公开资料。原稿 2026 年 12 月 25 日版由 12 月 27 日合并的 [PR #11](https://github.com/openai/math/pull/11) 加入，以下链接统一固定到 [修订 5fb5af03](https://github.com/openai/math/tree/5fb5af03)。本次取得八篇新论文的 TeX 摘要、导言及关键定义、主定理的源码片段；该修订与主分支返回的八份 TeX blob 标识均一致。四份 19 日前置原稿也已单独检查导言及标识。此处的标识定位版本，不表示全文逐条重证。原稿权利与许可遵循其自身声明，教材不搬运原稿全文。

## 2026 年 12 月 19 日版

- **H**，*The Riemann hypothesis for elliptic curves over Q and their symmetric powers*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)。§1.1–1.2、Theorems 1.1–1.2、Example wI:place、公式 (1.2)–(1.3)。第 1–3 章从评价余核、Frobenius 图与对数频率进入；原稿的全局高度和局部共同评价估计是独立外部输入。 源码 blob：12fe1d7513ec9d97d2b1977f44b4a49fa674d521。
- **R**，*On the Birch and Swinnerton–Dyer Conjecture for elliptic curves over Q*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex)。Theorem 1.1、Vanishing from points、Points from vanishing（thm:rank-upper、st:15.2）。第 21 章区分秩等式两向以及未给出一般首项。 源码 blob：04e0b4a41be2fdc88596c83f35bddeaec91e2a3f。
- **F**，*Finiteness of Tate-Shafarevich groups of abelian varieties over number fields*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex)。Theorem 1.1，Sha 有限性的研究结论；第 16、18、21 章外部输入。固定修订包括 Proposition 18.3 生成元计数修正，未改变定理陈述。 源码 blob：b0c0cd90f6a5ee366cd983c100a212f8a868ac50。
- **T**，*The Tate conjecture for divisors in positive characteristic*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex)。导言与摘要；声称正特征 Tate 除子定理及全局函数域 BSD。作为同批平行结果列入背景，本书主线为数域。 源码 blob：66d7275fe37cab2e6c5ea2a7ae5d510cde362134。

## 2026 年 12 月 25 日版

- **A**，*Artin holomorphy and positive interpolation*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex)。Theorems 1.1、1.2（main, halfline）、Definition Fourier matrices、Corollary 6.5；第 7–8 章使用 Artin 全纯与临界线、指定半线正插值。原稿承认 Alpöge 等此前的 Artin 全纯与 Dedekind RH 证明，不主张优先权。 源码 blob：150187d2bddedcc400914f9dac387408685ea3b3。
- **I**，*Synthetic arithmetic cohomology I. Construction and Riemann–Roch*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex)。§1、Definitions 2.1–2.7、Theorem 2.8（main:rr）、main:sections，§3 的 int:flags、§4 的 cr:limit 及 escaping-cut，§5 的 int:count、int:packet-lower、en:density、int:padding，§§11–12；第 4–12 章从格点计数、pole、seam、长度、能量及联合核引出实际接口；共同系统、正接缝、Čech 与零点恢复为外部输入。 源码 blob：baa17b301af694e34f6e3032f66b90453b97f398。
- **II**，*Synthetic arithmetic cohomology II. Comparison to Galois cohomology*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex)。导言 definitions galois-fiber、finite-values、compact-arithmetic，theorems main:cc、main:int、corollary intro:selmer-comparison；§2 loss/capacity、Definition 58.8、ad:defect。第 13–17 章为有限损失、有限标号、局部比较、Selmer 核及体积缺陷。 源码 blob：bdfac3df54f55721de97467202f0b5dab6b65a49。
- **III**，*Synthetic arithmetic cohomology III. Periods, heights and regulators*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex)。Theorem 1.1 main:relative、§1.1–1.2、lem:period-coordinates、Proposition 87.1、§92。第 18–20 章解释环路、半阿贝尔扩张、相对势差和共同整数格。 源码 blob：2bc8c0d47f29281f403e5f0e48dc1db8e278096f。
- **V**，*The strong Birch and Swinnerton–Dyer conjecture for elliptic curves over Q*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex)。Theorem 1.1 thm:bsd、§1.1–1.2、def:potential、秩零与一扭曲基准；第 19、21 章。真实高整数采样及基准校准不是书内的代数消元所能证明。 源码 blob：c2e7f91dee94b879909ed21b8987f74675427d92。
- **IV**，*Synthetic arithmetic cohomology IV. L-functions of abelian varieties*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex)。Theorems 1.2、1.3（main:geometric、main:center）、main:euler、Theorem 26.3，§1.1–1.2。第 19–21 章的恢复半势、相对差异及绝对 Lie 校准。标题中的 IV 为系列序号，在原稿内部的参考顺序为 VI。 源码 blob：e5ba830c4f0ee7cac46b789e0b441135cdc68199。
- **VII**，*The Birch and Swinnerton–Dyer conjecture for abelian varieties over number fields*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex)。Theorem 1.1 thm:bsd、导言平滑 Frobenius 迹界、Theorem 1.2 零自由延拓；第 21 章的完整公式、绝对值与符号。 源码 blob：4f3fe301e3ea1b321aff947c9361c4feff58fe99。
- **VIII**，*Artin twists and the equivariant Birch and Swinnerton–Dyer conjecture*。[PDF](https://github.com/openai/math/blob/5fb5af03/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/5fb5af03/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex)。导言 th:artin、cor:artin-coefficient、sec:quintic-derivatives；第 22 章扭曲秩、先导系数、一般复相位与整等变 Tamagawa 数猜想的开放边界。 源码 blob：d6233cb0052760910fae4065ac45b66799f2b460。


## 既有数学输入

基础材料包括曲线上的局部交、Hodge 指标定理、曲线 Riemann–Roch 和 Künneth、Hasse 界、椭圆曲线模性、Mordell–Weil 定理、Kummer 序列、有限群表示及 Artin 诱导。书内相关章节指出各自的调用。已有经典分册包括代数交叉理论、同调代数、Langlands 纲领入门与算术张量几何；原稿 H §1.2 的 Weil、Milne、Deligne、Ulmer 文献及 R §1、III §1、VII Theorem 1.1 的 Mordell–Weil、Tate 文献提供标准输入原文的具体定位。此处不重复撰写全部前置数学。

## 书内证明与尚待重建的接口

| 章 | 本书实际推导 | 外部输入及未重证 |
| --- | --- | --- |
| 1–3 | 局部 DVR 评价余核、Frobenius 筛选、三角核及 Laplace 延拓 | Hodge 指标、Hasse 界和模性；H 的一致加权迹估计 |
| 4–6 | 格点宽度、长度子对象 gap、接缝平移、有限张量联合核 | I 的全部 pole 的同时实现、长度完备化与有效接缝限制 |
| 7–8 | 能量平移、干涉、以正插值为输入的修正 | A 的 Artin 零点位置及正插值，I 的显式公式与对数权估计（书内推导紧性下界及修正的质量、支集约束）、signed seam 存在构造 |
| 9–12 | Euler 特征、曲面模型、二轴公式的条件推论、森林匹配式、频率读出与联合秩 | I 的同时 Čech 实现、真正 RR 及完整测试序列、乘法 jet 熵不等式；环图校正未定 |
| 13–17 | 有限损失链式法、有限标号正合模型、fiber 差分、cocycle 扩张、有限秩证书与初等因子、有限 log 体积 | II 的零代价站点的算术实现、导出比较及辅助系数、核型 log 行列式、共同长度缺陷；F 的 Sha 有限性 |
| 18–20 | 高度换基、周期块行列式、Euler 因子归一化及相对误差消元 | III、IV 的共同 marked realization、实际无限方块的局部收敛、调和延拓及全局 Lie 同构 |
| 21–22 | 秩与系数分离、相对扭曲代数、周期尺度不变及符号、表示分量与虚角色阶 | R、F、V、IV、VII、VIII 的研究结论；VII 的一致 Frobenius 迹估计和 VIII 的等变界线 |

## 形式化旁证及核验界线

[Family 387 的 Lean 指南](https://github.com/openai/math/blob/5fb5af03/lean/docs/387.md) 列十一项 Comparator 陈述，包括数域阿贝尔簇的强 BSD 与右半平面无零、有理椭圆曲线强 BSD 两种表述、椭圆曲线 RH、共轭特征形式解析秩、Artin 扭曲秩、Sato–Tate、单值群的相容性质、指定 Sha 主部、特定 Kato 长度公式。扭曲 Comparator 只给消失阶，Kato 的 zeta 类比较仍用 Lean 外的结论。它是作者给出的形式化范围，不等同于本库重新运行、核对形式命题语义、或独立审完全部论文。

### 独立形式化核验快照（截至 2026 年 12 月 28 日）

- [Andrew V. Sutherland（MIT）的独立核验记录](https://math.mit.edu/~drew/full-bsd/) 针对修订 `0364b3e06d1c` 的 family 387；页面标注 2026-12-27 17:27 UTC，11 项均已有导出，88 项检查中 70 项通过。数域强 BSD（NumberFieldBSD）的 Comparator 和 paranoid kernel 仍在运行，另六项检查已通过。这里的 88 是 11 项声明各八项核验的总数，和本书的 88 道练习无关，也不是此前 family 386 的 48 项检查。
- [Michael Rubinstein（Waterloo）的核验记录](https://mrubinst.github.io/openai-bsd-lean-check/)，[本次读取的状态源码快照](https://github.com/mrubinst/openai-bsd-lean-check/blob/88f5b6e8146d20a392dc6f8877f8b74cc9ab78d5/state.json)（2026-12-28 15:27 UTC 核对），报告同一作者修订的 18,108 个模块全部编译成功，已回放 18,085 个模块、余 23 个等待单独重测，Comparator 2/11、独立导出内核 3/6 通过。尚未完成的高内存检查不等于核验拒绝。两团队的模块计数口径不同，不宜直接加总。
- [同一修订的 NumberFieldBSD 挑战原文](https://github.com/openai/math/blob/0364b3e06d1c/lean/ComparatorChallenges/NumberFieldBSD.lean) 将 Hasse–Weil L 函数定义为在右半平面及中心点附近解析，并在绝对收敛区符合 Euler 乘积的函数；主定理包括有理点有限生成、局部平凡上同调类构成的 Sha 有限性、算术数据存在性以及中心消失阶与正首项公式。因此其声明不凭空推出全复平面亚纯延拓或函数方程；具体辅助定义与经典数学对象的语义对齐仍须另行核查。这里记录第三方实际核验的范围，不声称本书已复现其构造或证明。

本书的 88 道练习及书内有限模型推导尚未登记为本库已形式化对象。后续校验应逐条检查源陈述、假设、实际声明与公理边界，尤其是同时实现、无限核型行列式、绝对 Lie 坐标及零点全局分析的依赖。不能仅因原稿给出 Lean 入口就将整套理论计入本库的形式化覆盖。

[OpenAI/math 原始说明](https://github.com/openai/math/blob/5fb5af03/README.md) · [更新历史](https://github.com/openai/math/blob/5fb5af03/history.md)。官方称这些材料由未公开的内部模型产生，各项验证程度不同，未确认具体商品模型身份。
