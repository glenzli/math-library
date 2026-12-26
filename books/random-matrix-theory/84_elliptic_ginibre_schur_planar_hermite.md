# 第八十四章　转置位置的相关性：椭圆高斯矩阵与平面 Hermite 多项式

圆形复 Ginibre 系综的条目彼此独立，谱没有首选方向。如果让一对转置位置的条目适当相关，矩阵会从趋近 Hermitian 的情形过渡到趋近反 Hermitian 的情形，谱也因此发生方向性变化。高斯结构使依赖仍可完整地写入矩阵密度；Schur 分解后，特征值的平面权重从圆对称高斯变成各向异性高斯。对于这个权重，单项式不再正交，但经过一个简单的 Hermite 修正后，它们依然拥有精确范数与两项乘法递推。

## 84.1　两个 Hermitian 高斯阵构造一个非正规系综

固定实参数 $-1<\tau<1$。令 $H_1,H_2$ 为独立的未缩放 GUE 矩阵（对角元为实标准正态，严格上三角元为标准复高斯，下三角由共轭决定）。定义
$$
A=\sqrt{\frac{1+\tau}{2}}H_1+i\sqrt{\frac{1-\tau}{2}}H_2 .
\tag{84.1}
$$
实参数严格位于两端之间，故其实 Hermitian 部及虚 Hermitian 部都具有非退化高斯密度。对于非对角位置 $i\ne j$，直接由 GUE 条目协方差计算可知 $\mathbb E|A_{ij}|^2=1$、$\mathbb E[A_{ij}A_{ji}]=\tau$。当 $\tau=0$ 时可恢复完整的标准复 Ginibre 矩阵；$\tau\to1$ 时第一 Hermitian 因子相对占优，$\tau\to-1$ 时虚 Hermitian 因子占优。但本章在固定 $|\tau|<1$ 的全维情形进行变换。

**引理 84.1（椭圆高斯矩阵密度）。** (84.1) 关于所有复方阵的实面积测度的密度正比于
$$
\exp\left(-\frac{\operatorname{tr}(AA^*)-\tau\operatorname{Re}\operatorname{tr}(A^2)}{1-\tau^2}\right).
\tag{84.2}
$$

**证明。** 写 $A=S+iT$，$S=(A+A^*)/2$、$T=(A-A^*)/(2i)$ 为 Hermitian 矩阵。这是复方阵与一对 Hermitian 矩阵的实线性双射，Jacobian 为非零常数。由 GUE 密度 $\exp(-\operatorname{tr}H^2/2)$ 和 (84.1)，$S,T$ 的联合权重为
$$
\exp(-\operatorname{tr}S^2/(1+\tau)-\operatorname{tr}T^2/(1-\tau)).
$$
而 $\operatorname{tr}(AA^*)=\operatorname{tr}S^2+\operatorname{tr}T^2$，$\operatorname{Re}\operatorname{tr}(A^2)=\operatorname{tr}S^2-\operatorname{tr}T^2$（交叉项为互换次序的迹差或纯虚数）。代入即得 (84.2)。证毕。

非正规程度与 $\tau$ 的关系在此以概率模型而非单次矩阵的确定性约束出现。密度满维导致特征值几乎必然简单，由判别式的零集性质可知。

## 84.2　Schur 变换留下平面各向异性高斯

定义标量概率测度
$$
d\gamma_\tau(z)=\frac1{\pi\sqrt{1-\tau^2}}
\exp\left(-\frac{|z|^2-\tau\operatorname{Re}(z^2)}{1-\tau^2}\right)d^2z.
\tag{84.3}
$$
写 $z=x+iy$，其指数等于 $-x^2/(1+\tau)-y^2/(1-\tau)$，即 $x,y$ 独立中心实高斯，方差分别为 $(1+\tau)/2,(1-\tau)/2$。这说明 $\mathbb E|z|^2=1,\ \mathbb E z^2=\tau$。

**定理 84.2（椭圆 Ginibre 的联合谱形状）。** 给特征值作独立均匀编号，则其联合测度正比于
$$
|\Delta(z)|^2\prod_{j=1}^n d\gamma_\tau(z_j).
\tag{84.4}
$$

**证明。** 对 $A=UTU^*$ 作复 Schur 变换，(84.2) 中两个迹在酉共轭下不变。由于 $T$ 上三角，
$$
\operatorname{tr}(TT^*)=\sum_j |z_j|^2+\sum_{i<j}|T_{ij}|^2,\qquad
\operatorname{tr}(T^2)=\sum_j z_j^2.
$$
第二十章的 Schur Jacobian（引理 20.1）只给对角谱的 $|\Delta(z)|^2$。所以严格上三角条目权重为彼此独立的复高斯指数 $\exp(-|T_{ij}|^2/(1-\tau^2))$，积分只贡献与谱无关的常数；剩余对角权即 (84.3)。固定编号时的旗标体积及均匀标签也只贡献全局常数。因此得 (84.4)。证毕。

尤其给定整个简单带标签谱后，上三角条目是独立复高斯数，复方差为 $1-\tau^2$，而不再是圆形 Ginibre 的方差一。

## 84.3　构造平面 Hermite 正交多项式

对整数 $k\ge0$，以生成函数定义首一多项式 $P_k$：
$$
e^{tz-\tau t^2/2}=\sum_{k=0}^\infty P_k(z)\frac{t^k}{k!}.
\tag{84.5}
$$
它们的低阶项为 $P_0=1,P_1=z,P_2=z^2-\tau,P_3=z^3-3\tau z$。当 $\tau=0$ 时回到单项式。

**引理 84.3（正交性与范数）。** 在复平面高斯概率测度 $\gamma_\tau$ 下，
$$
\int P_j(z)\overline{P_k(z)}\,d\gamma_\tau(z)=k!\,\delta_{jk}.
\tag{84.6}
$$

**证明。** 令 $Z=x+iy$ 具有 (84.3) 的分布。对实参数 $t,s$，用独立正态的指数矩，允许复系数（高斯积分的整函数延拓，或实高斯的幂级数展开）有
$$
\mathbb E e^{tZ+s\bar Z}
=\exp\left(\frac{\tau t^2+2ts+\tau s^2}{2}\right).
$$
因此
$$
\mathbb E\!\left[e^{tZ-\tau t^2/2}e^{s\bar Z-\tau s^2/2}\right]=e^{ts}.
$$
在 $t=s=0$ 的邻域，指数及各固定阶导数均可由高斯密度乘 $e^{C|Z|}$ 和多项式控制，故可交换求导与积分。左右分别取 $t^js^k$ 的系数，因 $\tau$ 实，第二个生成函数的系数为 $\overline{P_k(Z)}$，得到 (84.6)。首一性也从 (84.5) 直接看出。证毕。

**命题 84.4（归一化谱与乘法递推）。** 对 $n$ 个带标签谱点，(84.4) 的归一化形式及核为
$$
d\mathbb P(z)=\frac{|\Delta(z)|^2}{n!\prod_{k=0}^{n-1}k!}\prod_i d\gamma_\tau(z_i),\qquad
K_{n,\tau}(z,u)=\sum_{k=0}^{n-1}\frac{P_k(z)\overline{P_k(u)}}{k!}.
\tag{84.7}
$$
写 $p_k=P_k/\sqrt{k!}$、$p_{-1}=0$，则
$$
z p_k(z)=\sqrt{k+1}\,p_{k+1}(z)+\tau\sqrt{k}\,p_{k-1}(z).
\tag{84.8}
$$

**证明。** 用首一三角换基将 Vandermonde 写成 $P_{j-1}(z_i)$ 的行列式，展开绝对平方，按 (84.6) 对各变量积分。仅相同排列有非零积分，每项为 $\prod_k k!$，共 $n!$ 项，得第一式。第二式由正交归一函数构造投影核，展开核行列式即得到第一式。最后，(84.5) 对 $t$ 求导，比较系数得 $P_{k+1}=zP_k-\tau kP_{k-1}$，再除以 $\sqrt{k!}$ 即得 (84.8)，其中 $k=0$ 的低阶项解释为零。证毕。

这里的核是相对于各向异性基准概率测度 $\gamma_\tau$，而非直接相对于复平面面积；要得到后者的一点密度须再乘基准密度 (84.3)。下一章将利用 (84.8) 的相邻步结构计算大维数的全部混合谱矩，直接读出极限椭圆。

## 习题

[查看本章题解](SOLUTIONS.md#第八十四章)

<div data-mb-exercise="ch84-ex01">

**习题 84.1。** 对 $i\ne j$，直接用两个独立 GUE 的对应条目证明 $\mathbb E[A_{ij}A_{ji}]=\tau$ 和 $\mathbb E|A_{ij}|^2=1$；写出 $\tau=0$ 时 (84.2) 的简化形式。

</div>

<div data-mb-exercise="ch84-ex02">

**习题 84.2。** 从 (84.5) 写出 $P_4(z)$，验证它与 (84.8) 对应的首一递推一致，并计算它的平方范数。

</div>

<div data-mb-exercise="ch84-ex03">

**习题 84.3。** 对 $n=1$ 直接写出谱概率密度，再求 $\mathbb E(\operatorname{Re}z)^2$、$\mathbb E(\operatorname{Im}z)^2$ 与 $\mathbb E z^2$；比较 $\tau$ 正负时的方向变化。

</div>

<div data-mb-exercise="ch84-ex04">

**习题 84.4。** 对 $n=2$，用两个独立的 $\gamma_\tau$ 标量直接积分 $|z_1-z_2|^2$，验证 (84.7) 的归一化常数分母为二。

</div>

<div data-mb-exercise="ch84-ex05">

**习题 84.5。** 在 $n=2$ 时写出核 $K_{2,\tau}(z,u)$ 的显式表达，计算其一点强度在 (84.3) 测度下的积分，并解释为何此处核本身不显含 $\tau$ 但平面谱分布仍依赖 $\tau$。

</div>
