# 习题解答

## 第一章

<div data-mb-solution="tensor-copy-path-solution" data-mb-for="tensor-copy-path">

**解答 1.1。** 在 $b$ 取映射 $e_i\otimes e_j\mapsto\mathbf1_{i=j}e_i$。
两条线的端点展开后只留下 $i=j$ 的项，对应三点的同一个标签。若把该映射改为
$e_i\otimes e_j\mapsto\mathbf1_{i=j}$，就只剩 $\sum_i e_i^{(a)}\otimes
e_i^{(c)}$，是 $a,c$ 的连线。

</div>

<div data-mb-solution="tensor-two-party-rank-solution" data-mb-for="tensor-two-party-rank">

**解答 1.2。** 逐点限制在两点情况下为矩阵左乘和右乘，不能增加秩。秩为 $r$
的矩阵经可逆行、列变换化为 $I_r$ 加零块，零块可投影删掉也可用包含映射补回，
故与 $I_r$ 双向限制。例如 $\begin{pmatrix}1&2&0\\0&0&1\end{pmatrix}$
可减掉第二列中的第一列分量再删除零列，得到秩二单位矩阵。

</div>

## 第二章

<div data-mb-solution="spectrum-direct-sum-vs-sum-solution" data-mb-for="spectrum-direct-sum-vs-sum">

**解答 2.1。** 乘积公理给出两项谱值 $\varphi(X)^n,\varphi(X)^{n+1}$，
再用直和可加性。以 $\mathbb Q$ 上的单位张量 $U$ 为例，$U+U=2U$ 与 $U$
可逆限制，故谱值为 $1$。$U\oplus U$ 的谱值为 $2$。

</div>

<div data-mb-solution="spectrum-shared-label-solution" data-mb-for="spectrum-shared-label">

**解答 2.2。** 在每个位置把一对指标 $(i,j)$ 重编号为同一个 $ab$ 值的指标。
这个基置换给出所需双向限制。每个非平凡切割的秩都是 $ab$，$n$ 次幂的秩为
$(ab)^n$。共享指标的逐值展开给出相等的张量秩上界，故渐近秩为 $ab$。

</div>

## 第三章

<div data-mb-solution="geometry-square-width-solution" data-mb-for="geometry-square-width">

**解答 3.1。** 四顶点的均宽为 $2$，对角线长 $\sqrt2$，边长为 $1$。
三个答案依次为 $2\log_2q,\sqrt2\log_2q,\log_2q$。中心属于四点或
相对两点的凸包，在这两种情况下价格保持。在相邻两点的情形，中心和原两点
围成的三角形周长为 $1+\sqrt2$，新价格为
$(1+\sqrt2)\log_2q/2$。

</div>

<div data-mb-solution="geometry-local-copy-solution" data-mb-for="geometry-local-copy">

**解答 3.2。** 增量至多为 $(3/2-1)\log_2q=\tfrac12\log_2q$。
取只在原两点有共享指标的张量，新增副本后是三点共享指标。由均宽法则，
其价格增量恰好达到该值。

</div>

## 第四章

<div data-mb-solution="cut-rank-zero-norm-error-solution" data-mb-for="cut-rank-zero-norm-error">

**解答 4.1。** $E=0$。命题 4.1 给一个 $I_r$ 块，限制到此块得到
$Z_0=I_r-G_0$，故 $Z_0$ 本身整数且模 $2$ 等于 $I_r$，因为 $q\ge1$。
将行列式模 $2$ 可得 $1$，于是这个 $r$ 阶子式非零。该推理适用于任意 $b$。

</div>

## 第五章

<div data-mb-solution="modular-error-denominator-solution" data-mb-for="modular-error-denominator">

**解答 5.1。** 每个输出项的局部系数积的分母至多为 $2^{kbn}$，
且都整除这个数。因此输出的每项在 $2^{(c-kb)n}\mathbb Z$ 中，求和仍在同一
格中。$c>kb$ 给正的整除指数增长率。

</div>

<div data-mb-solution="modular-why-even-radix-solution" data-mb-for="modular-why-even-radix">

**解答 5.2。** 偶性保证 $B^{cn}\mathbb Z\subseteq 2^{cn}\mathbb Z$。
若 $B=3$，即使 $3^{10n}$ 具有很高的三进整除性，它的二进赋值仍等于零。
剩余绝对误差的舍入本身并不会改变这个事实。

</div>

## 第六章

<div data-mb-solution="two-error-norm-tail-solution" data-mb-for="two-error-norm-tail">

**解答 6.1。** 在 $j>ln$ 时 $2^{j-ln}>1$。把它乘到对应项上并对所有
$0\le j\le n$ 求和，上界为
$2^{-ln}(1+\epsilon+2\epsilon)^n=2^{(\alpha-l)n}$。
边界输入的均方根初始倍数只为 $2^{O(N)}$。由于 $n/N=R\to\infty$ 且
$l-\alpha>0$ 固定，$2^{(\alpha-l)n}$ 压过 $2^{O(N)}$ 后还小于任意
$2^{-cN}$。

</div>

<div data-mb-solution="two-error-equilateral-solution" data-mb-for="two-error-equilateral">

**解答 6.2。** 单位正三角形的均宽为 $3/2$。每个独立二值标签贡献 $3/2$，
故理想目标价格为 $3n/2$。第六章的渐近界给 $\mathcal P_2(Z_n)\ge
3n/2-o(n)$。次指数多个项的求和代价为 $o(n)$，于是至少一项的加权线长
不低于 $3n/2-o(n)$。

</div>

## 第七章

<div data-mb-solution="flat-corners-lower-bound-solution" data-mb-for="flat-corners-lower-bound">

**解答 7.1。** 左侧为两个对角线平方之和，即 $2+2=4$。右侧四边平方
之和为 $4$。令 $m$ 为一个对角线的中点。四点式的最后一步对另一对角线
使用 $d(B,D)\le d(B,m)+d(m,D)$ 和 $(u+v)^2\le2u^2+2v^2$。
两步等号给 $m$ 位于 $BD$ 上且距两端等远，所以它是共同中点。

</div>

<div data-mb-solution="flat-linear-gap-solution" data-mb-for="flat-linear-gap">

**解答 7.2。** $\log_2(1+b/E)\le\log_2(1+(\log_2E)^8)
=O(1+\log_2\log_2E)$。命题 7.3 的亏损是 $o(E)$，而固定比例节省为
$\gamma E$。两者在 $E$ 充分大时不能兼有。

</div>

## 第八章

<div data-mb-solution="number-field-quadratic-unit-solution" data-mb-for="number-field-quadratic-unit">

**解答 8.1。** 两个无限处的值为 $3+2\sqrt2$、$3-2\sqrt2$，乘积为 $1$，
故加权对数互相抵消。$u$ 与其逆 $3-2\sqrt2$ 都是代数整数，所以每个
有限处的绝对值及其倒数都至多为 $1$，因而等于 $1$。

</div>

<div data-mb-solution="number-field-trace-multiple-solution" data-mb-for="number-field-trace-multiple">

**解答 8.2。** 每项 $\xi U_i$ 都属于 $m\mathcal O_K$，其迹属于
$m\mathbb Z$。在一个复处，迹计入 $2\operatorname{Re}(\xi U)$。
如果 $U$ 在该处接近实目标，而 $\xi$ 接近 $1/2$，这对共轭项的总和
接近一份实目标。

</div>

## 第九章

<div data-mb-solution="transfer-both-sheets-solution" data-mb-for="transfer-both-sheets">

**解答 9.1。** 化简结果为 $U+bV$，其中 $U=aB+C$，$V=aA$。
在两叶取值 $Y_+,Y_-$ 后，$U=(Y_++Y_-)/2$、$V=(Y_+-Y_-)/(2b)$，
因 $a\ne0$，$b$ 可除。对 $r$ 个互异的根，依次代入 $1,b,\ldots,b^{r-1}$
的基即可得到可逆 Vandermonde 方程组。

</div>

<div data-mb-solution="transfer-radius-balance-solution" data-mb-for="transfer-radius-balance">

**解答 9.2。** 正贡献为 $\rho g^2tQ/3\ge tH/(3g^2)$，当 $g\to0$，
它支配其他处的 $O(tH+q)$ 损失。若只有 $\rho Q\ge H$，只保证正贡献
至少 $g^2tH/3$，其量级反而比损失小，不能由该估计推出覆盖。

</div>

## 第十章

<div data-mb-solution="exterior-symmetric-rank-solution" data-mb-for="exterior-symmetric-rank">

**解答 10.1。** 长度一的两个非零区块都是简单张量，谱值为零，故
$M_1=2\ln2$。用两列公式得到
$M=2\ln(e^0+e^{(2\ln2)/2})=2\ln3$。

</div>

<div data-mb-solution="exterior-greedy-basis-solution" data-mb-for="exterior-greedy-basis">

**解答 10.2。** 先取权 $6$ 的 $e_1$。权 $5$ 的列也是 $e_1$，舍去。
权 $3$ 的 $e_1+e_2$ 与已选列独立，合成一个权 $9$ 的基。任何基都至多
取前两列中的一个，所以权 $9$ 已最优。

</div>

<div data-mb-solution="adelic-gaussian-cut-parity-solution" data-mb-for="adelic-gaussian-cut-parity">

**解答 10.3。** 码的大小为 $4$，单点投影的大小为 $2$，双点投影的大小
为 $4$。故每个非平凡切割的秩是 $2\cdot4/4=2$。正三角形投影中，非平凡
切割正好出现在极值之间。高斯切割公式乘上 $\ln2$ 后给
$W(S)\ln2=\tfrac32\ln2$。

</div>

## 第十一章

<div data-mb-solution="square-two-budgets-solution" data-mb-for="square-two-budgets">

**解答 11.1。** 对数范数的上界为 $-40+120t$，至多为 $-10$ 要求 $t\le1/4$。
谱价的上界为 $h+2-24t$，至多为 $h-4$ 要求 $t\ge1/4$。
故 $\alpha=1/4$，两条预算都在阈值处取等。

</div>

## 第十二章

<div data-mb-solution="adelic-diagonal-loss-solution" data-mb-for="adelic-diagonal-loss">

**解答 12.1。** 若 $\ell$ 是不同于 $p$ 的有理素数，两个初等因子
都是 $\ell$ 处单位，$P_\ell=\ln2=H$ 且 $F_\ell=1$，亏损为零。
无限处的奇异值为 $1,p^m$。取 $\lambda=s=1$，其软和尺度为 $3/2$，
所以 $P_\infty=\tfrac32\ln(1+p^{2m/3})$。

</div>

<div data-mb-solution="adelic-bridge-identity-solution" data-mb-for="adelic-bridge-identity">

**解答 12.2。** 两点间距从 $s$ 增至 $s+2g$，故 $H(I_d)=s\ln d$、
$H(I_d')=(s+2g)\ln d$，代入定义得 $m=0$。单位奇异值给
$P_\infty(I_d)=(s+\lambda/2)\ln d$，有限处的单位 Smith 因子给
$P_v(I_d)=s\ln d$，且 $F_v(I_d)=1$。左侧因此等于
$(\lambda/2)\ln d$。右侧只比它少
$g\log_2d\,\ln\cosh(\lambda\ln2/g)$，该项在 $g\to\infty$ 时趋于零。

</div>

## 第十三章

<div data-mb-solution="filtration-conditional-entropy-solution" data-mb-for="filtration-conditional-entropy">

**解答 13.1。** 固定 $E(X)=(x,y)$，输出是 $(x+z,y+z)$，$z$ 均匀。
所以有恰好两种等概率输出，熵为 $\ln2$。两位有同一个未知增量 $z$，
并且其和始终是 $x+y$，故只提供一个独立的新位。

</div>

<div data-mb-solution="filtration-output-volume-solution" data-mb-for="filtration-output-volume">

**解答 13.2。** 关系行 $R=(1,-2)$ 的核由 $(2,1)$ 张成。
两种输出沿此单位方向的平方长度分别为 $4/5$ 和 $1/5$。
因此总对数体积分别为 $\tfrac{\lambda}{2}\ln(4/5)$ 和
$\tfrac{\lambda}{2}\ln(1/5)$，差为 $\lambda\ln2$，对应 $x=2y$ 的换基。

</div>

## 第十四章

<div data-mb-solution="period-orbit-torus-solution" data-mb-for="period-orbit-torus">

**解答 14.1。** 右乘可逆矩阵 $C$ 给出环面与其代数轨道之间的代数同构，
所以轨道维数为 $2$。由所有关系定义的代数闭包含此轨道，故 $C$ 的全部条目
生成的域在 $\overline{\mathbb Q}$ 上超越次数至少为 $2$。

</div>

<div data-mb-solution="period-smith-loss-solution" data-mb-for="period-smith-loss">

**解答 14.2。** 联合观测的核由 $x=0,\ 8y=0\bmod 2^m$ 给出，
有 $2^{\min(3,m)}$ 个元素。联合像有 $2^{2m-\min(3,m)}$ 个元素。
每条读数的 $x$ 系数都是 $1$，所以分别都有 $2^m$ 个像。相乘会忽略两条读数
之差是 $8$ 的倍数所带来的重叠。

</div>

## 第十五章

<div data-mb-solution="spectral-height-scalar-solution" data-mb-for="spectral-height-scalar">

**解答 15.1。** $H(c)=0$，而任何尺度 $\lambda$ 的局部泛函都给同一个
$P_\lambda(c)=\lambda\ln|c|_v$。对各 $p$ 的处权取和，有限处亏损之和为
$-\lambda\sum_{v\nmid\infty}n_v\ln|c|_v
=\lambda\sum_{v\mid\infty}n_v\ln|c|_v$，即无限高度预算。
标量规则已经唯一指定了所有局部值。

</div>

<div data-mb-solution="newton-nested-rows-solution" data-mb-for="newton-nested-rows">

**解答 15.2。** $(6/5)^5=7776/3125>2$ 给 $\delta>0$。
此时 $n/5=2$。$(1,1),(1,3)$ 随 $a=1$ 的整行在第一状态删去。
$(3,1)$ 所在的行经过第一状态，随后因 $b=1$ 在第二状态删去。
$(3,3)$ 同时通过两个阈值，属于保留部分。

</div>

## 第十六章

<div data-mb-solution="witt-two-digits-solution" data-mb-for="witt-two-digits">

**解答 16.1。** 给定 $a,c$ 后，两个输入的第二位 $b,d$ 仍独立且均匀。
用 16.1 节的 Teichmüller 写法，乘积第二位为 $ad+bc$。若 $a=c=0$，
恒为零，熵为零。否则至少一个系数非零，线性读数均匀遍历 $\mathbb F_q$，
因此条件熵为 $\ln q$。

</div>

<div data-mb-solution="witt-scalar-contact-solution" data-mb-for="witt-scalar-contact">

**解答 16.2。** 记 $\kappa=(\ln p)/p$。按 $0,0,1$ 读，三次贡献依次为
$0,0,2\kappa$。按 $0,1,0$ 读，贡献为 $0,\kappa,\kappa$。
每一对不同槽的层各贡献一次 $\kappa$，所以总量都为 $2\kappa$。

</div>

## 第十七章

<div data-mb-solution="spectral-height-weight-solution" data-mb-for="spectral-height-weight">

**解答 17.1。** 对 $c=2,d=1$ 有 $2c-d=3$。当 $T=3$，要在整段维持平台
需 $w\ge1$ 且 $3w\le3$，故 $w=1$。当 $T=4$，最优权为 $\sqrt3/2$，
并且 $b_4(2,1)=1-(2-\sqrt3)^2/3<1$。

</div>

<div data-mb-solution="spectral-height-balanced-metric-solution" data-mb-for="spectral-height-balanced-metric">

**解答 17.2。** 每个归一质量 $p_i=1/3$。
三条约束 $q_{12}+q_{13}=q_{12}+q_{23}=q_{13}+q_{23}=2/3$
给唯一的边权 $q_{ij}=1/3$。任意两行的行列式平方为 $3/4$，故
$K_{ij}=4(1/3)^2(3/4)=1/3$，与 $q_{ij}$ 一致。单位度量使三条行的长度都
为 $1$，达到命题给出的最优总对数长度 $0$。

</div>

## 第十八章

<div data-mb-solution="grid-path-price-solution" data-mb-for="grid-path-price">

**解答 18.1。** 三点记 $u,v,w$。两份共享标签张量的分组乘积为
$\sum_{a,b=1}^{q}e_a^{(u)}\otimes(e_a\otimes e_b)^{(v)}\otimes e_b^{(w)}$。
将 $v$ 与 $u,w$ 分开，两个指标对都完整出现，展开矩阵是重编号的
$I_{q^2}$。指定布置的每条边长为 $2$，加性给总价 $4\log_2 q$。

</div>

<div data-mb-solution="grid-movable-source-solution" data-mb-for="grid-movable-source">

**解答 18.2。** 要最大化 $\omega(3\sqrt b\,\ell/4-e\ell^2)$。
二次项系数为负，顶点 $\ell_*=3\sqrt b/(8e)$ 落在 $[0,1]$，
因为 $1\le b\le e$。代入得到节省 $9\omega b/(64e)$。

</div>

## 第十九章

<div data-mb-solution="applications-function-field-abc-solution" data-mb-for="applications-function-field-abc">

**解答 19.1。** $W=2t(1-t^2)+2t^3=2t$。根基为 $t(t-1)(t+1)$，
次数 $3$，最大次数 $2$，界取等。在特征 $p$ 取 $A=t^p$、
$B=(1-t)^p$ 和 $C=1$。两导数均为零，根基次数只有 $2$，而最大次数是
$p$。这正是特征零假设在非零子式处的作用。

</div>

<div data-mb-solution="applications-common-jet-solution" data-mb-for="applications-common-jet">

**解答 19.2。** 在该 jet 环中 $(2+u)^{-1}=3+u$，因为
$(2+u)(3+u)=6+5u=1$。第二个乘子为 $u(3+u)=3u$。
相乘后得到 $1$、$u$，按系数 $1,u$ 取读数的矩阵是 $I_2$。

</div>

## 第二十章

<div data-mb-solution="applications-pairwise-coprime-solution" data-mb-for="applications-pairwise-coprime">

**解答 20.1。** 若 $i,j,k$ 都至少为 $3$，Beal 命题给共同素因子，
违背 $\gcd(x,y)=1$。所以至少一个指数至多为 $2$。等指数的两两互素解
已经是原始解，用相同推理排除 $n\ge3$。对一般解先除去三个底数的共同
因子，再排除得到的原始解。

</div>

<div data-mb-solution="powerful-two-lattices-solution" data-mb-for="powerful-two-lattices">

**解答 20.2。** 第一例 $N(t)=3,N(s)=1$，归一范数为 $3,1$。
$t^2s^3=-1+2\sqrt{-2}$，实部是 $-1$，而 $3^2\cdot1^3=9=n+1$。
第二例 $N(t)=1,N(s)=6$，归一范数为 $1,6/2=3$。
$t^2s^3=4+10\sqrt{-2}$，实部是 $4$，而 $1^2\cdot3^3=27=n+2$。
缺失的邻项依次为 $7$ 和 $23$，各自即赋值为一的素数。

</div>
