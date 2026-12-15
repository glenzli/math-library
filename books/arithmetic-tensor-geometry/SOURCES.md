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
  2014 年。Theorem 4 给树上界，Propositions 7、9 和 Example 10 给割多样度表示与均宽。
  两位作者的讲稿把欧氏张量几何的相容性写成谱多样度的条件。
  [2014 年论文](https://doi.org/10.46298/dmtcs.2080) ·
  [讲稿](https://www.maths.otago.ac.nz/~dbryant/EuclideanTensorSlides.pdf)
- Huanyi Zhou，*Asymptotic spectral geometry and the complexity of tensors*，
  2026 年 11 月 28 日公开，12 月 7 日修订为 v3。§3–4 研究谱度量、共享标签、
  辅助指标消去及三阶谱值区域。[Zhou 原稿](https://arxiv.org/abs/2611.38525v3)
- Urs Lang 与 Viktor Schroeder，*Kirszbraun’s theorem and metric spaces
  of bounded curvature*，Geom. Funct. Anal. 7 (1997), 535–560。
  本书在第 6 章使用从欧氏子集到完备 CAT(0) 空间的保 Lipschitz 常数延拓，
  可见 Alexander、Kapovitch、Petrunin 的 Theorem 5.4。
  [现代陈述与证明](https://arxiv.org/abs/1012.5636v3)

## 算术张量几何与后续

- OpenAI，*Arithmetic tensor geometry*，12 月 11 日版。§2 给两种误差下的秩界。
  §5 给模限制、谱对偶与平坦问题。§§6–8 给高精度提升、边界通量和双误差界。
  §§9–15 的网络加速及控制器在第 7 章展开。§16 给多项式证书与跨处传递。
  §17 将其用于重复区块矩阵积。附录 A、B 给群码张量和评分外幂。
  纸面源码首页的成稿日期为 12 月 9 日。
  [原稿与源码位置](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026)
- OpenAI，*Adelic comparison for tensors and Hodge filtrations*，12 月 11 日版。
  §§2.2–2.5 由分块比较、平面最小性和微观方格构造目标。随后用高度估计、
  局部正则化、共享标签增益和同时选择给出阿代尔比较。§2.10 的桥不等式联系
  Frobenius 范数与算子范数。§§3–7 构造呈示空间、能量及椭圆激活。
  第十三章沿 §§8–9 证明扫掠守恒、霍奇网格、相邻型的能量估计、秩二校准、
  两锚测量和算术传输，并展开体积集中如何给整张试验表选出同一对嵌入。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)
- Christophe Cornut，*On Harder–Narasimhan filtrations and their compatibility with tensor products*，
  2018 年，§2。有限长模格上的实滤过给出 CAT(0) 度量的先例，可与第十三章
  由移位体积得到的距离公式对照。[论文](https://cml.centre-mersenne.org/item/CML_2018__10_2_3_0/)
- Carlos T. Simpson，*Higgs bundles and local systems*，1992 年，§§2、4。
  第十三章的水平估计使用其中的曲率计算与霍奇连接分解。
  [论文](https://www.numdam.org/articles/10.1007/BF02699491/)
- OpenAI，*Monodromy and algebraic relations among periods*，12 月 11 日版。
  §6 的实际轨道估计和 §7 的周期轨道界为第 14 章的数论输入。§8 给三种实现的
  相容呈示及横截旗的生成。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)
- OpenAI，*Simultaneous adelic comparison and arithmetic tensor geometry*，
  12 月 14 日版。第 15 章使用开头同时比较定理和 §2 的 Newton 截面、
  高度预算。第 16 章从幂查询导出局部频窗，证明有限环上的周期饱和、
  Witt 高阶见证、乘法份额、碰撞与共同容量。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)
- OpenAI，*Absolute spectral height inequalities on the projective line*，
  12 月 14 日版。§2 是绝对谱高度、共同槽、接触与两层模型，§3 是度量优化，
  后段给校准、滤过体积和谱高度的推导。第 17 章证明无穷处度量优化、单区间的
  局部权重最优，并接上两个区间的常数计算。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- Wojciech Banaszczyk，*New bounds in some transference theorems in the
  geometry of numbers*，Math. Ann. 296 (1993), 625–635，(2.2)。
  第 8 章使用格覆盖半径乘对偶格最短长至多维数的一半。
  [论文](https://doi.org/10.1007/BF01445125)
- G. David Forney, Jr. 与 Mitchell D. Trott，*The dynamics of group codes:
  state spaces, trellis diagrams, and canonical encoders*。第 10 章用切口两侧的
  公共商表示状态，随后构造沿投影次序的群码实现。[群码论文](https://arxiv.org/abs/cs/0408038)
- David Bryant 与 Paul Tupper，*Linear and sublinear diversities*，Theorems 5、7。
  第 10 章把位置上的次线性函数表示成紧凸集的支撑函数，并用 Minkowski 和
  表达分块后的上下界。[作者版](https://arxiv.org/abs/2412.07092v3)
- Karl-Theodor Sturm，*Probability measures on metric spaces of nonpositive
  curvature*，2003 年，§§4、6。第 11 章由方差不等式推导直线和势能平均
  所需的等号条件。[作者版](https://www.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Karl-Theodor_Sturm/papers/paper41.pdf)

## 应用原稿与算例

- OpenAI，*Paths, trees, and grids separate Valiant’s hierarchy*，§§2–5。
  第 18 章沿格网的支路证明超多项式下界。图族分类和边界模型可接着读原稿。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf)
- OpenAI，*The abc conjecture*，§§2–13。第 19 章从三个整数探针、
  共同证书和有限障碍推出有反例的高度区间数。指定高度截止值使用
  *Vojta’s conjecture and strong Bombieri–Lang* 的三标记射影线及附录 A。
  [abc 原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf) ·
  [Vojta 原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
- OpenAI，*The Erdős–Mollin–Walsh conjecture and gaps in powerful
  progressions*，§§15–16。第 20 章从覆盖上的加权高度推出间隔界，并推导
  理想格枚举的两个有限方程。配套材料附公差一、二的候选表、见证素数的
  Pratt 证书及重新枚举入口。正文所引的有限搜索结论包括候选表的覆盖性。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf) ·
  [枚举与验证材料](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/verification/computations/README.md)
- OpenAI，*The extended Riemann hypothesis for Dedekind zeta functions*，
  §§2–5。附录展开整数的 Vandermonde 预算、剩余标签与精确标签的区别、
  高位插值，并用原稿两条界完成矛盾。Michael Rubinstein 发起的导读和
  独立 Lean 复核日志给出另一条阅读路线。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) ·
  [导读与核验记录](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/)
- OpenAI，*An exponential bound for sunflowers*，第一部分。附录用字符和
  复制引理、错配纠正递推和平面价证明固定花瓣数的界。第二部分改进底数对
  花瓣数的依赖。
  [原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf)

## 正文的证明范围

| 章节 | 书内推导 | 所用外部输入 |
| --- | --- | --- |
| 1–3　张量限制、渐近谱与欧氏均宽 | 局部构造、严格比较、换域、凸性、复制增量、平面均宽 | Strassen 的非严格半环对偶，高维三角形支撑函数稠密性 |
| 4–7　双误差与模谱几何 | 切割秩、模对偶、边界通量、格盒放大、插点、整数移位交叉分解与范数刚性。第 7 章证明有限换线式、六点收缩、端口图、负载减半、短地址置换、轨线接驳及控制器预算，并推出升维 | Kirszbraun 延拓、CAT(0) 平行集分解及双调排序网络的层结构 |
| 8–9　域迹与算术传递 | 高度和覆盖、证书截断与插值、无限处传递、有限处提升 | 数域格论的覆盖界，以及模谱平坦 |
| 10　群码、带评分的外幂 | 高斯切割公式、沿段复制、有限长度误差、任意秩的最高权列基期望与固定因子的矩阵积证书 | 相容欧氏谱值与次线性函数的支撑函数表示。一般重复矩阵积的隐藏指标压缩见 ATG §17 |
| 11–12　阿代尔比较 | 分块谱点比较、最小平面、微观方格与边界提取、局部正则化、同时选择与桥不等式 | 第 7 章的平坦存在、CAT(0) 重心及有理锥有限生成 |
| 13　霍奇网格与传输 | 呈示模格、两链度量、CAT(0) 完备化、张量子商的中心项、有帽分次。Laurent 图、边界变分、闭曲面反射、局部交替项、亚纯系数传输。相位判定、退出估计及其旋转平均，theta 矩阵、尖点修正与热流比较给网格，再经有限带分辨、柯西校准、体积集中取得共同嵌入 | 标准恒等线的张量演算、实线性变换的有限带实现、控制小矩阵的热位估计。闭面证明使用经典的拟共形坐标性质和 Kirchheim 度量微分 |
| 14　周期关系 | 移动截面的单值识别、标量图及连接微分词、饱和特化与有界帧、粗盘的嵌入包界、密集字符检测、实际轨道的有理性和整格指数、同批推前与周期关系；素数对数算例 | 尖点种子的存在、精盘的高度与质量输入、算术特化的 Fourier 窗集中、一般复 Schanuel 的专门论证。单值识别使用硬 Lefschetz、不变循环及射影 Radon 反演 |
| 15–16　同时比较与高阶读数 | 可数紧性、加权 Gauss 系数和 Newton 截面、Bose 测度、剖面转移、周期饱和、Witt 高阶容量与乘法、评价主核、共同槽消去与接触 | 扇区锥值的极限构造、拼接和极限探针的完备性 |
| 17　射影线的绝对高度 | 两层核、度量优化、单区间常数、卷积门的双齐次度数和乘法树校准。由前缀上的容量、滤过体积、对称幂及逐轮换旗推出绝对谱高度，兼及任意旗权、独立阶数与系数子域。级联幂张量、Newton 截面与两次三角分解给出无限处联合窗和接触情形 | 第 15–16 章的 Newton 截面、扇区拼接、条件支持与定点读数，经典的 Chebotarev、Minkowski 第二定理及 Dirichlet 显式公式工具 |
| 18　格网状态和 | VNP 表示、平衡切口、电路严格分离及定量下界 | 欧氏谱系统与平面格网的切边估计。额外的边界电路命题使用原稿的退化论证 |
| 19　$abc$ | 整数探针、指定目标的 Witt 辅助多项式、共同 jet。用极化、容错译码、有理盒扩张、两项秩误差和隐藏位置测试证明有限障碍，推出反例区间界和通常的不等式 | 第 12 章的处选择、有限域近似的共同谱值；指定目标的有效截止值使用移动二元式及三标记截断 Vojta |
| 20　强幂数 | 固定底域的双层谱比较与相对不同抵消，覆盖的高度与接触、活动及非活动处的一阶界、最优权和两组加权常数、任意公差下界、两个截止值及理想格约化与递归覆盖。逐项复核两表候选及其素数见证 | 前章的输出校准、相容系数帧和有限探针规则，完整有限搜索的运行记录，Beal 定理 |
| 附录　素数过剩、向日葵 | 行列式预算、高位插值、黎曼零点反证；等值测试的字母表无关界与向日葵的平面指数上界 | 素数过剩定理、全域阿代尔比较的剩余域形式、容许族上的算术上界、高位张量构造；第三、七章的欧氏谱系统 |

## 全书证明的补写顺序

第十四章与第十七章分属两条证明链。周期链依赖第十三章的同时传输；绝对谱高度链
从第十五章的同时处律出发，经过第十六章的有限环与高阶读数，进入第十七章的全局比较。
绝对谱高度及其加权版本随后用于第二十章。第十九章由自己的共同证书和有限障碍
给出另一条全局比较，用来约束高度相隔充分远的反例。

| 次序 | 可交付的证明 | 用来核对是否接通的结果 |
| --- | --- | --- |
| 1　[第十七章](12_joint_comparison_height.md)及其无限处输入 | §§17.6–17.15 从高阶读数、卷积门和乘法树的校准推出主高度不等式与独立阶数版本。§§17.16–17.17 给出频窗的级联、有限处价格和无限处变形，并计算两套三角枢轴。 | 由幂张量与共同度量推出 §17.10 的联合费用，含接触频带的统一估计。第 20.2 节所用的加权特化见第 4 项。 |
| 2　[第十三章](11_filtrations_and_periods.md)的解析基础 | §§13.5–13.7 已补云空间、分次、闭曲面能量、亚纯传输、相位判定及椭圆比较场。继续展开热位小矩阵估计及有限带仿射排列的底层实现。 | 从第十二章的处泛函与呈示体积出发，得到二线种子及柯西泄漏界，再调用本章的网格和共同选择证明。 |
| 3　[第十四章](period_orbits.md) | 已补移动截面的单值识别、两种盘上的共同嵌入包界，并从种子和算术特化推导横截旗、整轨道格指数与共同推前。两圈 Fourier 窗的集中和尖点种子的构造仍用原稿。 | 从第十三章的分次及传输，经有限阵列集中恢复同一个中心测量，再由共同核推出周期轨道的维数下界。 |
| 4　[第十九章](13_applications.md)与[第二十章](powerful_progressions.md) | 第十九章已从辅助 Witt 多项式、共同证书及有理传输推到有限障碍。补移动二元式与三标记截断高度的有效常数来源。第二十章有加权特化、两种公差的格枚举覆盖论证与逐行见证复核。 | 由已经证明的反例区间界推进到单目标的显式截止值。完整重跑两种公差的枚举可按固定版本的复现说明执行。 |
| 5　其余基础及[进阶专题](advanced_topics.md) | 第 7 章已补整数移位交叉分解。补第 10 章一般重复矩阵乘积的压缩和第 15 章统一尺度的局部函数轴；补清扩展黎曼假设使用的素数过剩、算术上界和高位张量构造。 | 正文各章的跨章调用有带假设的定理或引理；进阶专题各自标清它们从主线取得什么，并给一组贯穿到结论的算例。 |

完成时逐条核对主定理的假设、量词和极限顺序，并从每个应用反查依赖链。
原稿独有的结构性引理需要书内证明或有证明的附录。经典外部定理保留准确陈述和出处，
再核对章节算例、练习及 Lean 对照是否与正文同版本。

## Lean 命题对照

| 原仓库编号 | 可用于对照的范围 |
| --- | --- |
| [379](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md) | 有限维欧氏空间的价格构造、带假设的均宽公式及若干复杂度应用。 |
| [382](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md) | 超越论的若干结论。核验目标省去了原论文中的一般张量界、霍奇滤过比较和周期单值化定理。 |
| [383](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md) | $abc$、截断 Vojta 和相关的高维结论。 |
| [384](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md) | Dedekind zeta、Dirichlet、Hecke、Artin 等对应的零点命题。 |
| [385](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) | Beal、Fermat 的目标与对应证明。Beal 所走的形式化证明与纸面证明不同。 |

命题对照用于定位准确陈述。阅读时可由各页进一步进入 Comparator 目标、证明文件和
核验配置。本书的证明范围以正文证明表为准。
