# Approximation theory — Ch.14 exact source map

Fixed source revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`. Pinned Lean 4.29.1, Mathlib 5e932f97. Ten source objects, five paired exercise answers; exact source spans and declarations in JSONL.

- 7–13 definition h-ddc224230863464e: 实际给定误差下，多项式系数线性约束为网格 q≥0、两边约束、采样分母归一化。 真实 polynomial eval 线性映射及残差线性映射，精确约束等价；固定 ε 而非额外自由变量。
- 15–17 proposition h-8e7711ccdcb2d0ce: 网格无解严格排除全一致误差≤ε；反向不成立。 任意合法正分母候选按采样分母和缩放得到线性可行，已验收第13章实际最优可达。另构造真实 f=x(1−x) 的两点网格零误差与全域最优严格正反例。
- 21–25 definition h-58c332721c935165: 实际 Bernstein 基展开、非负单位分配、系数共同下界给全区间分母下界；高阶表示不改变多项式。 用 Mathlib 真实 bernsteinPolynomial，真实多项式展开等式与逐点正组合。
- 27–43 theorem h-471f60e2fde1216f: 正多项式的高阶 Bernstein 系数终于统一严格正；完整单项式变换、积公式、统一 O(1/N) 界。 真实二项系数乘积、降阶、有限和重排；任意 2j≤N,N>0 的显式 j²/N 误差含 k<j，累加 K(q)=Σ|q_j|j²；实际紧区间最小值 η 后统一 η/2。固定原度线性映射评估，不产生额外未知数。
- 47–58 proposition h-2b4797278f4d2a34: 实际商导数界和最近网格 Lipschitz 全域上界，精确常数。 任意实际 p,q、q≥δ>0、f Lipschitz、η 网格覆盖；真实范数 P0,P1,Q1，实际导数及 convex 区间均值界；真实有限最大值和全连续映射一致范数。
- 64–68 exercise h-480bde9ae7853b9f: 原 q=(x−1/2)^2−1/16 两端3/16，乘8/3后各1/2，网格零误差；中间负且1/4、3/4真实根。 实际多项式、端点网格归一化与反例严谨核证。
- 70–74 exercise h-761cf822b1b10c66: 二阶系数 (1/3,−1/6,1/3)、全域最小1/12；五阶六项精确、正下界1/30。 真实 q，配方恒等式及最小点；高阶真实系数与全域凸组合下界。
- 76–80 exercise h-f83f143b2b5f59c9: f=x,r=x/(1+x)，实际网格值0,1/6,1/2，最大1/2；分项界5/4、直接导数界11/16、真实误差1/2。 实际三个节点覆盖半径 1/4、实际 P0=P1=Q1=1、q≥1、L=1；实际余项导数1−(1+x)^−2 属于[0,3/4]，均值界及真实单调性/端点最优。
- 82–86 exercise h-bef39570d7114a76: 端点目标−1,1及常分子，ε<1 任意分母次数均无网格解；若全域 |f|≤1，严格最佳误差1。 实际次数零多项式、两个采样约束确切推 p=0 且分母两端为零矛盾；用已验收的严格下界与合法零函数给相等。
- 88–92 exercise h-cea4594da6db851f: q=1+X−X² 任意 N≥2 的系数1+k/N−k(k−1)/(N(N−1))=1+k(N−k)/(N(N−1))≥1；仍实际二次。 原多项式 degree2、严格系数公式和一般线性映射承载的证书；实际全区间下界1。

Only earlier accepted RationalBest and its exact dependencies imported in project. No shared entry mutation.
