# 原始资料与证明范围

OpenAI 原稿及其形式化范围以下列仓库修订为准。纸面版的日期与公开发布日期可不同。
同名正文的定理编号引用此修订下的 PDF 或源码，正文中的命题编号为本书编号。
[OpenAI/math，2026 年 12 月 15 日快照](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676)

## 欧氏张量几何

- OpenAI，*Euclidean geometry in the asymptotic spectrum of tensors*，
  2026 年 11 月 24 日。§2 给局部归一化、严格谱比较和换域，§3 给线段插入和
  外代数凸性，§4 给交叉刚性与测地几何，§5 给复制增量与均宽，§6 给 Hilbert
  空间上等距不变的评价，后半部给升维构造。本书第 2–3 章展开关于归一化、严格
  比较、换域、共同移动和均宽的论证，平面多边形的最后一步用边长平衡分解。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
- Volker Strassen，*The asymptotic spectrum of tensors*，J. Reine Angew.
  Math. 384 (1988), 102–152。半环的非严格渐近比较使用 Wigderson 与 Zuiddam，
  *Asymptotic spectra: theory, applications, and extensions*，2025 作者版
  定义 2.4、3.1 和定理 3.22。[作者版](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf)
- David Bryant 与 Paul Tupper，*Diversities and the geometry of hypergraphs*，
  均宽多样度及树上界的背景。更早的谱度量与共享标签给出 Haochen Zhou，
  *Asymptotic spectral geometry and the complexity of tensors*，arXiv v3，
  §3–4。[Zhou 原稿](https://arxiv.org/abs/2611.38525v3)
- Urs Lang 与 Viktor Schroeder，*Kirszbraun’s theorem and metric spaces
  of bounded curvature*，Geom. Funct. Anal. 7 (1997), 535–560。
  本书在第 6 章使用从欧氏子集到完备 CAT(0) 空间的保 Lipschitz 常数延拓，
  可见 Alexander、Kapovitch、Petrunin 的 Theorem 5.4。
  [现代陈述与证明](https://arxiv.org/abs/1012.5636v3)

## 算术张量几何与后续

- OpenAI，*Arithmetic tensor geometry*，12 月 11 日版。§2 给两种误差下的秩界。
  §5 给模限制、谱对偶与平坦问题。§§6–8 给高精度提升、边界通量和双误差界。
  §§9–15 给缺失维数下的网络加速及控制器。§16 给多项式证书与跨处传递。
  附录 A、B 给群码张量和评分外幂。纸面源码首页的成稿日期为 12 月 9 日。
  [原稿与源码位置](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026)
- OpenAI，*Adelic comparison for tensors and Hodge filtrations*，12 月 11 日版。
  §2 的阿代尔比较由初始高度估计、局部正则化、共享标签增益和同时选择给出。
  该节末桥不等式联系 Frobenius 范数与算子范数。§§3–8 定义传输空间、过滤网格
  及其能量，§9 给算术传输和同时选嵌入。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)
- OpenAI，*Monodromy and algebraic relations among periods*，12 月 11 日版。
  §6 的实际轨道估计和 §7 的周期轨道界为第 11 章的数论输入。§8 给三种实现的
  相容呈示及横截旗的生成。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)
- OpenAI，*Simultaneous adelic comparison and arithmetic tensor geometry*，
  12 月 14 日版。开头同时比较定理、§2 的 Newton 截面和高度预算，与后段
  的有限域频窗、Witt 高阶读数为第 12 章的输入。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)
- OpenAI，*Absolute spectral height inequalities on the projective line*，
  12 月 14 日版。§2 是绝对谱高度、共同槽、接触与两层模型，§3 是度量优化，
  后段给校准、滤过体积和谱高度的推导。第 12 章独立算出单区间的局部权重最优。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- Wojciech Banaszczyk，*New bounds in some transference theorems in the
  geometry of numbers*，Math. Ann. 296 (1993), 625–635，(2.2)。
  第 8 章使用格覆盖半径乘对偶格最短长至多维数的一半。
  [论文](https://doi.org/10.1007/BF01445125)

## 正文的证明范围

| 内容 | 正文承担的推导 | 进入证明的外部输入 |
| --- | --- | --- |
| 张量限制、渐近谱与欧氏均宽 | 局部构造、严格比较、换域、凸性、复制增量与平面均宽 | Strassen 的非严格半环对偶。高维三角形支撑函数稠密性 |
| 双误差与模谱几何 | 切割秩界、模预序和对偶、固定块提升、终端高精度界、边界通量、格盒误差放大、模谱插点和升维矛盾 | 交叉刚性、Kirszbraun 延拓、升维的压缩和控制器构造 |
| 域迹与算术传递 | 高度和覆盖的量化、证书截断与插值、无限处传递、有限处提升 | 经典数域和格论结论，及上述模谱平坦输入 |
| 阿代尔比较 | 高度排斥的随机提升与迹、局部正则化、加性选择、共享位贡献、同时选择与比较不等式 | 最小模平坦与方格提取，群码的高斯切割公式 |
| 霍奇滤过与周期 | 有限格精确性、读数条件熵、轨道的有理下降和超越次数推论 | 霍奇状态场及能量、算术传输与共同核 |
| 同时比较、射影高度和应用 | 统一尺度律、两层读数优化、二次型细分。对截断计数、指数和完全幂的明确推论 | 绝对谱高度的全局体积比较与各应用所需的专门定理 |
| 评分外幂 | 有限长度误差和两列逻辑分布公式 | 任意秩的极限识别 |

## Lean 命题对照

| 原仓库编号 | 可用于对照的范围 |
| --- | --- |
| [379](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md) | 有限维欧氏空间的价格构造、带假设的均宽公式及若干复杂度应用。 |
| [382](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md) | 超越论的若干结论。核验目标省去了原论文中的一般张量界、霍奇滤过比较和周期单值化定理。 |
| [383](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md) | $abc$、截断 Vojta 和相关的高维结论。 |
| [384](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md) | Dedekind zeta、Dirichlet、Hecke、Artin 等对应的零点命题。 |
| [385](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) | Beal、Fermat 的目标与对应证明。Beal 所走的形式化证明与纸面证明不同。 |

命题对照用于定位准确陈述。阅读时可由各页进一步进入 Comparator 目标、证明文件和
核验配置。本书的证明范围以上一节的正文表为准。
