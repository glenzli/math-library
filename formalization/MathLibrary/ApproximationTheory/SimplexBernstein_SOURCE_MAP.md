# Approximation theory — Ch.57 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Actual simplex multinomial polynomial, categorical product distribution and covariance, Euclidean concentration, uniform modulus, fourth moment and C² Hessian bias. Mathlib Bernstein, multinomial coefficient, finite Jensen and Taylor results reused; no local dependency or shared-entry change.

- 5–22 theorem h-1c887d06d462f9fa: 实际单纯形多项权 Bernstein 正线性收缩、常量、真实总次数≤n及d=1还原。 真实 Fin(d+1) 多项系数和重心概率、网格采样、正和与一致范数；MvPolynomial 仿射坐标逐因子总次界和实际求值，一元权及重标证明。
- 24–42 theorem h-18f7d6787aeedd1b: 真实独立分类序列、其有限乘积概率和多项分布、实际期望及仿射再现。 利用实际多元多项式生成函数系数匹配独立样本计数分布，有限纤维逐项重排；乘积概率分解、真实中心和与混合二阶矩。
- 44–60 theorem h-5cfb5b3801e92b54: 紧单纯形、实际欧氏距离与一致模量及上确界范数、尾界、统一收敛与 Lipschitz L/√n。 真实紧集及范数/欧氏距离比较、Heine-Cantor、一致范数/modulus sSup；Markov 二阶矩尾和真实误差逐项界。
- 62–79 theorem h-d800bad907993751: 开邻域 C² 真实 Hessian Taylor 首项，混合协方差、统一 Voronovskaya 根尺度及二次多项式精确。 实际 CLM 双导数、线段 Taylor 拉格朗日、中间点 Hessian 与算子范数一致连续；线性项零、双线性展开实际协方差，真实四阶余项及统一收敛。
- 83–87 exercise h-0b549d3440e99830: 真实多项权非负、和1、节点非负且总和≤1，常数保持及收缩。 精确重心与网格定义，multinomial factorial 及真实多项式和、正算子及绝对和界。
- 89–93 exercise h-5737d41925ac30da: 实际均值、任意坐标协方差、非对角负相关及欧氏平方迹≤1/n。 实际中心化样本平均与精确混合矩，迹按坐标求和、单纯形总和限制。
- 95–99 exercise h-fd9ac9549400b8ee: 二维 x1² 与 x1x2 的精确 Bernstein 偏差及符号。 直接由真实样本乘积和中心协方差计算平方及交叉，按 n 缩放精确，无余项。
- 101–105 exercise h-fdfc73f820e69273: 真实 Hölder α∈(0,1] 误差 L n^{-α/2}，不依赖外加维系数。 有限概率 Jensen 凹幂、真实欧氏平方距离期望界及一致逐点误差。
- 107–111 exercise h-f203bc2814f756de: 实际独立中心样本四阶精确组合、各坐标≤3/n²、欧氏四次≤3d²/n²及平方尾界。 中心和分解二项四次递推（单出现消零），1,3n(n−1)系数精确；实际四次矩缩放、Cauchy-Schwarz及大距离平方≤四次/δ²。
