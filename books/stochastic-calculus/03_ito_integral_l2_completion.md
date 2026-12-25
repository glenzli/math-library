# 第三章　把阶梯过程逼近到极限还剩下哪些性质

设想我们在时刻 $u$ 不用刚看到的布朗位置 $B_u$，而用较早的读数 $B_{u/2}$ 作系数。纸上能做的是先画一张时间表：在每格的左端读出系数，在格内保持不变，再把这个数乘上该格的布朗增量。把各格的乘积相加，就得到一个随机变量。换一张更细的时间表，算出的结果会逐渐稳定吗？如果两个人采用不同的刻度，却都在逼近同一套读数，他们会得到同一个极限吗？还有一件事要核查：从某个确定时刻看，后面各格的增量在读数时条件均值为零。许多格拼起来，再取一次极限，这个零均值还保得住吗？单看每格有多细，回答不了这些问题。我们需要一种能控制整个随机和的误差的距离。

## 3.1 先量两套系数的差距

固定 $0<T<\infty$。在概率空间 $(\Omega,\mathcal F,\mathbb P)$ 上，设 $(\mathcal F_u)_{0\le u\le T}$ 是滤过，$B$ 是相对于该滤过的标准实布朗运动，取联合可测且几乎必然路径连续的版本。具体地，$B_0=0$ 几乎必然，$B_u$ 对 $\mathcal F_u$ 可测；对任意 $0\le v<w\le T$，增量 $B_w-B_v$ 独立于 $\mathcal F_v$，服从 $N(0,w-v)$。只要求 $B$ 适应还不够。后面要用的是，左端已有的信息没有提前透露这段增量。

被积过程放在乘积测度空间 $E_T=L^2([0,T]\times\Omega,du\otimes\mathbb P)$ 中，所用的 $\sigma$ 代数是 $\mathcal B([0,T])\otimes\mathcal F$。记
$$
\|H\|_T=\left(\mathbb E\int_0^T |H_u|^2\,du\right)^{1/2},
\qquad
\|X\|_2=(\mathbb E|X|^2)^{1/2}.
$$
第一把尺子量过程：把每个时刻的均方误差按时间累积。第二把尺子量随机变量。$E_T$ 中的相等是乘积测度下的几乎处处相等，因而单独改动一个时刻的取值，不改变这个空间中的元素。

**定义 3.1（简单适应过程与闭包）。** 若 $G\in E_T$ 有代表元
$$
G_u=\sum_{i=0}^{m-1}\xi_i\mathbf 1_{(t_i,t_{i+1}]}(u),
\qquad
0=t_0<t_1<\cdots<t_m=T,
$$
其中分割是确定的，且每个 $\xi_i\in L^2(\Omega,\mathcal F_{t_i},\mathbb P)$，就称 $G$ 为简单适应过程。所有这类元素组成 $\mathcal S_T$。“简单”是说时间方向上分格，并不要求 $\xi_i$ 只能取有限个值。记
$$
\mathcal H_T=\overline{\mathcal S_T}^{\,\|\cdot\|_T}.
$$
也就是说，$H\in\mathcal H_T$ 当且仅当 $H\in E_T$，且存在 $G_n\in\mathcal S_T$ 使 $\|G_n-H\|_T\to0$。若 $T=0$，时间范数下只有零元素，积分取空和 $0$；下文继续讨论 $T>0$。

第一章定理 1.6 在自然滤过下证明了简单 Itô 等距。这里滤过可以更大，但同一计算仍成立：令 $Y_i=\xi_i(B_{t_{i+1}}-B_{t_i})$。由本章的增量独立性，$\mathbb E[Y_i^2]=(t_{i+1}-t_i)\mathbb E|\xi_i|^2$，且 $\mathbb E[Y_i\mid\mathcal F_{t_i}]=0$。若 $i<j$，则 $Y_i$ 对 $\mathcal F_{t_j}$ 可测，故 $\mathbb E[Y_iY_j]=0$；各项平方可积，交叉乘积也可积。因此
$$
J_T(G)=\sum_{i=0}^{m-1}\xi_i(B_{t_{i+1}}-B_{t_i}),
\qquad
\|J_T(G)\|_2^2
=\sum_{i=0}^{m-1}(t_{i+1}-t_i)\mathbb E|\xi_i|^2
=\|G\|_T^2. \tag{3.1}
$$
把一格细分，原系数仍对各新左端可测，而各小段的增量相加就是原增量，所以 $J_T$ 不变。若两种表示给出同一个 $E_T$ 元素，就把它们放到共同分割上。每格长度都为正，差的时间范数为零，故对应的系数几乎必然相等。这样，$J_T$ 不依赖表示；在共同分割上对系数做线性组合，也说明 $\mathcal S_T$ 是线性空间，$J_T$ 是线性的。

式 (3.1) 的平方不是第二章计算二次变差时用的增量平方和。第二章 2.1–2.2 讨论的是：在 $[0,T]$ 的确定分割上，若最大格长趋于零，则 $\sum_i(B_{t_{i+1}}-B_{t_i})^2$ 在 $L^2(\mathbb P)$ 中趋于 $T$。那里是每格先平方，再相加；式 (3.1) 是先把带系数的增量相加，再取整个和的二阶矩。即使分割很粗，简单等距也已经成立，不需要等待平方变差的极限。

## 3.2 让积分和随系数一起收敛

真正要比较的不是同一张时间表上的两次计算。两列阶梯可能用完全不同的刻度，却都逼近同一个 $H$。共同分割让我们可以直接相减，而简单等距把相减后的积分误差换回系数误差。

**定理 3.2（闭包上的积分与等距）。** 设 $0<T<\infty$，$B$ 是相对于 $(\mathcal F_u)$ 的标准布朗运动，$\mathcal S_T,\mathcal H_T$ 如定义 3.1，$J_T$ 如式 (3.1)。则存在唯一的连续线性映射
$$
I_T:\mathcal H_T\longrightarrow L^2(\Omega,\mathcal F_T,\mathbb P)
$$
使它在 $\mathcal S_T$ 上等于 $J_T$。记 $I_T(H)=\int_0^T H_u\,dB_u$。对所有 $H,K\in\mathcal H_T$，
$$
\|I_T(H)-I_T(K)\|_2=\|H-K\|_T,\qquad
\mathbb E|I_T(H)|^2=\mathbb E\int_0^T |H_u|^2\,du. \tag{3.2}
$$

**证明。** 取 $G_n\in\mathcal S_T$ 使 $\|G_n-H\|_T\to0$。在共同分割上，$G_n-G_m$ 仍是简单适应过程。由线性与式 (3.1)，
$$
\|J_T(G_n)-J_T(G_m)\|_2
=\|G_n-G_m\|_T
\le \|G_n-H\|_T+\|G_m-H\|_T.
$$
因此这些积分和是柯西列。它们都属于 $L^2(\Omega,\mathcal F_T,\mathbb P)$，由这个空间的完备性，有一个均方极限，暂记作 $I_T(H)$。若另一列 $\widetilde G_n$ 也逼近 $H$，同一个估计给出
$$
\|J_T(G_n)-J_T(\widetilde G_n)\|_2
\le \|G_n-H\|_T+\|\widetilde G_n-H\|_T\longrightarrow0.
$$
所以两列的极限相同。

若 $G_n$、$K_n$ 分别逼近 $H$、$K$，则对任意实数 $\alpha,\beta$，$\alpha G_n+\beta K_n$ 逼近 $\alpha H+\beta K$。对简单积分的线性等式取均方极限，得到 $I_T$ 的线性。对简单过程取常值近似列，得到 $I_T=J_T$。再对 $\|J_T(G_n)\|_2=\|G_n\|_T$ 取极限，得到 $\|I_T(H)\|_2=\|H\|_T$；用在线性差 $H-K$ 上，就得到式 (3.2) 的距离等式，也得到连续性。任何连续延拓在 $H$ 处都必须取同一个极限，故延拓唯一。

这里不要求分割互相嵌套，也没有把“网格变细”当成系数收敛的证明。要检验一个新过程，仍须证明它属于 $\mathcal H_T$，例如直接给出简单近似并估计误差。本章不以逐时适应代替这个条件。构造给出的也是随机变量的均方极限，而不是对任意近似列都逐轨道收敛的保证。

## 3.3 截出一段，再问它的条件平均

想从确定时刻 $s$ 往后算，原时间表上却未必有 $s$ 这个刻度。对阶梯过程，可以先在 $s$ 处切一刀。到了闭包中，仍然先在被积过程上截出所需的时段，然后才谈积分和条件期望。

**命题 3.3（确定时段的条件矩）。** 设 $0<T<\infty$，$B$ 是相对于 $(\mathcal F_u)$ 的标准布朗运动，$H\in\mathcal H_T$，$I_T$ 为定理 3.2 的积分。对任意确定的 $0\le s\le t\le T$，令 $P_{s,t}H=\mathbf 1_{(s,t]}H$。则 $P_{s,t}H\in\mathcal H_T$，可以记
$$
Z_{s,t}(H)=\int_s^t H_u\,dB_u=I_T(P_{s,t}H),
\qquad I_t(H)=Z_{0,t}(H).
$$
$I_t(H)$ 有 $\mathcal F_t$ 可测的代表元，且 $Z_{s,t}(H)=I_t(H)-I_s(H)$。以下条件期望等式几乎必然成立：
$$
\begin{aligned}
\mathbb E[Z_{s,t}(H)\mid\mathcal F_s]&=0,\\
\mathbb E[I_t(H)\mid\mathcal F_s]&=I_s(H),\\
\mathbb E[Z_{s,t}(H)^2\mid\mathcal F_s]
&=\mathbb E\!\left[\int_s^t |H_u|^2\,du\,\middle|\,\mathcal F_s\right].
\end{aligned} \tag{3.3}
$$
当 $s=t$ 时，这一段的积分为零；特别地，$I_0(H)=0$。

**证明。** 取简单近似 $G_n\to H$。把 $s,t$ 插入 $G_n$ 的分割，去掉重复刻度，再将区间外系数置零，便得到简单过程 $P_{s,t}G_n$。由于
$$
\|P_{s,t}G_n-P_{s,t}H\|_T\le\|G_n-H\|_T,
$$
截出的过程仍在闭包内。指标函数之差 $\mathbf 1_{(0,t]}-\mathbf 1_{(0,s]}$ 等于 $\mathbf 1_{(s,t]}$，故定理 3.2 的线性给出积分之差。对 $P_{0,t}G_n$，每一项所用的系数和增量都对 $\mathcal F_t$ 可测。这些简单积分按定理 3.2 在均方下收敛到 $I_t(H)$。它们也是 $L^2(\Omega,\mathcal F_t,\mathbb P)$ 中的柯西列，故该空间的完备性给出了所需的可测代表元。

先算简单过程在 $(s,t]$ 上的条件均值。每个积分项形如 $\xi(B_w-B_v)$，其中 $s\le v<w\le t$，$\xi$ 对 $\mathcal F_v$ 可测且平方可积。乘积可积，而且对任意 $A\in\mathcal F_v$，增量独立性给出
$$
\mathbb E[\mathbf 1_A\xi(B_w-B_v)]
=\mathbb E[\mathbf 1_A\xi]\,\mathbb E[B_w-B_v]=0.
$$
故这一项给定 $\mathcal F_v$ 的条件均值为零。由塔式法则，给定 $\mathcal F_s$ 的条件均值也为零，于是有限和仍为零。条件 Jensen 不等式给出 $\|\mathbb E[X\mid\mathcal F_s]\|_2\le\|X\|_2$。按式 (3.2)，$Z_{s,t}(G_n)$ 在均方下趋于 $Z_{s,t}(H)$；条件期望不会放大这个误差，所以零条件均值保留到极限。再用 $I_s(H)$ 的 $\mathcal F_s$ 可测性，得到式 (3.3) 的第二行。

为核查条件二阶矩，任取 $A\in\mathcal F_s$。对截在 $(s,t]$ 内的简单过程，再乘上 $\mathbf 1_A$，系数仍对各格的左端可测，因为这些左端不早于 $s$。相应的简单积分也恰好乘上 $\mathbf 1_A$。在输入范数和输出范数中，乘这个指标都不会放大误差。因此取极限得到 $\mathbf 1_A P_{s,t}H\in\mathcal H_T$，且
$$
I_T(\mathbf 1_A P_{s,t}H)=\mathbf 1_A Z_{s,t}(H).
$$
对这个输入应用式 (3.2)，便有
$$
\mathbb E[\mathbf 1_A Z_{s,t}(H)^2]
=\mathbb E\!\left[\mathbf 1_A\int_s^t |H_u|^2\,du\right].
$$
两边指标后面的变量都可积，且等式对所有 $A\in\mathcal F_s$ 成立。这正是式 (3.3) 第三行的条件期望刻画。

这些等式是对每一对给定的 $s,t$ 而言的。条件均值为零不等于这段积分独立于过去；条件二阶矩就可能随过去的读数而改变。

## 3.4 台阶追得上不停更新的读数吗

**例 3.4（用半个时刻以前的读数）。** 在 3.1 节的布朗运动设定下，令 $H_u=B_{u/2}$，$0\le u\le T$。则 $H\in\mathcal H_T$，但 $H$ 在 $E_T$ 中不等于任何简单适应过程。对任意确定的 $0\le s\le t\le T$，
$$
\mathbb E\!\left[\int_s^t B_{u/2}\,dB_u\,\middle|\,\mathcal F_s\right]=0,
\qquad
\mathbb E\left|\int_s^t B_{u/2}\,dB_u\right|^2=\frac{t^2-s^2}{4}.
$$

**解。** 联合可测性来自 $B$ 的联合可测性，且 $\mathbb E|H_u|^2=u/2$，所以 $H\in E_T$。对正整数 $n$，取 $t_i=iT/n$，在 $(t_i,t_{i+1}]$ 上用 $B_{t_i/2}$ 作系数，得到 $G_n$。这个系数平方可积，并且在 $t_i$ 时已经可知，故 $G_n\in\mathcal S_T$。由布朗增量的方差公式，
$$
\|H-G_n\|_T^2
=\sum_{i=0}^{n-1}\int_{t_i}^{t_{i+1}}\frac{u-t_i}{2}\,du
=\frac{T^2}{4n}.
$$
这就验证了闭包条件。按式 (3.2)，用这张时间表算出的简单积分 $J_T(G_n)$，与极限积分的均方误差也恰好是 $T^2/(4n)$。命题 3.3 给出所求条件均值；对截出的过程应用式 (3.2)，二阶矩就是 $\int_s^t (u/2)\,du=(t^2-s^2)/4$。

还要排除一种可能：这个过程只是看起来不像台阶，却与某个台阶过程等价。若真有这样的表示，任选其中一个正长度的格子，记其系数为 $\xi$。由乘积测度下的相等，对格内几乎每个确定的 $u$，都有 $B_{u/2}=\xi$ 几乎必然。于是可以在同一格里取两个不同的时刻 $u<v$，使这两个等式都成立。但两次读数之差的二阶矩为 $(v-u)/2>0$，不可能几乎必然为零。

## 3.5 平方可积还不够：系数从哪里来

延迟读数用的是过去。反过来，把稍后才知道的结果填入较早的一格，时间图像仍然是一块台阶。问题不在它像不像台阶，而在它能否由不偷看未来的台阶逼近。

**反例 3.5（提前使用后来一段的增量）。** 在 3.1 节的设定下，取确定时刻 $0\le a<c<b\le T$，令 $K_u=(B_b-B_c)\mathbf 1_{(a,b]}(u)$。则 $K\in E_T$，却不属于 $\mathcal H_T$。若把它硬当作一格来套用简单积分的乘法，形式结果 $(B_b-B_c)(B_b-B_a)$ 既没有给定 $\mathcal F_a$ 的零条件均值，也不满足等距。

**证明。** 写 $Y=B_b-B_c$。有 $\|K\|_T^2=(b-a)(b-c)<\infty$。对任意 $G\in\mathcal S_T$，取定义 3.1 中的分段代表元；在每个确定的 $u\in(a,c]$，这个 $G_u$ 对 $\mathcal F_u$ 可测，而 $Y$ 独立于 $\mathcal F_c$，因而也独立于 $G_u$。由于 $\mathbb E Y=0$，
$$
\mathbb E|Y-G_u|^2=(b-c)+\mathbb E|G_u|^2\ge b-c.
$$
仅对 $(a,c]$ 积分，就得到 $\|K-G\|_T^2\ge(c-a)(b-c)>0$。这个下界与 $G$ 的分割无关，所以不存在趋近 $K$ 的简单适应过程列。

形式乘积为 $Z=YX+Y^2$，其中 $X=B_c-B_a$。给定 $\mathcal F_c$，第一项的条件均值为零，第二项的条件均值为 $b-c$；再用塔式法则，$\mathbb E[Z\mid\mathcal F_a]=b-c>0$。另外，$X,Y$ 是独立的中心正态变量。展开 $Z^2$，用中心正态变量的四阶矩等于方差平方的三倍，得到
$$
\mathbb E Z^2=(c-a)(b-c)+3(b-c)^2
=\|K\|_T^2+2(b-c)^2.
$$
闭包不是用来补救这类形式乘法的。它保留的是左端可测的简单积分在均方距离下能传递到极限的性质。

这一闭包也可用可预测性描述：[第五十四章 54.2 节](54_continuous_local_martingale_bracket_and_ito_formula.md)证明，确定区间和左端已知的事件生成可预测 $\sigma$-代数，阶梯过程在该代数的平方可积空间中稠密。布朗钟对应 $\mathrm ds\,\mathrm d\mathbb P$；换成一般连续局部鞅时，依其二次变差重新定义这份测度。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

以下各题沿用 3.1 节的布朗运动设定和本章积分记号。

<div data-mb-exercise="ch03-ex01">

**练习 3.1（两段积分的混合矩）。** 设 $H,K\in\mathcal H_T$，$0\le s\le t\le T$，$0\le r\le v\le T$，所有端点都确定。用等距证明
$$
\mathbb E[Z_{s,t}(H)Z_{r,v}(K)]
=\mathbb E\int_0^T \mathbf 1_{(s,t]\cap(r,v]}(u)H_uK_u\,du.
$$
特别说明两个区间没有正长度的交集时，左边等于什么。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（逐点消失的尖峰）。** 对 $n\ge1$，令 $\varepsilon_n=T3^{-n}$，$G_n(u)=\varepsilon_n^{-1/2}\mathbf 1_{(0,\varepsilon_n]}(u)$。证明 $G_n$ 在每个时刻都趋于零，但 $\|G_n\|_T$ 不趋于零。令 $Z_n=J_T(G_n)$，计算 $Z_n-Z_{n+1}$ 的分布，并判断 $(Z_n)$ 有没有依概率极限。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（时间上的均方连续）。** 设 $H\in\mathcal H_T$。证明 $t\mapsto I_t(H)$ 作为取值于 $L^2(\mathbb P)$ 的映射，在整个 $[0,T]$ 上连续。若 $G_n\in\mathcal S_T$ 且 $\|G_n-H\|_T\to0$，再证明
$$
\sup_{0\le t\le T}\|I_t(G_n)-I_t(H)\|_2\le\|G_n-H\|_T.
$$

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（零条件均值与独立性）。** 取确定的 $0<s<t\le T$，$X\in L^2(\Omega,\mathcal F_s,\mathbb P)$，令 $Z=\int_s^t X\,dB_u$，即以 $X\mathbf 1_{(s,t]}$ 为被积过程。证明：$Z$ 独立于 $\mathcal F_s$，当且仅当 $|X|$ 几乎必然为常数。各举一个非常数系数 $X$，使 $Z$ 分别独立和不独立于 $\mathcal F_s$。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（把一个积分化成普通时间积分）。** 取确定的 $0<a<T$ 和 $X\in L^2(\Omega,\mathcal F_a,\mathbb P)$。设 $H_u=X(u-a)\mathbf 1_{(a,T]}(u)$。构造左端阶梯近似，证明 $H\in\mathcal H_T$，并验证
$$
\int_a^T H_u\,dB_u=X\int_a^T (B_T-B_u)\,du
$$
几乎必然成立。右边是对连续轨道作普通时间积分。再求所得随机变量的二阶矩。

</div>
