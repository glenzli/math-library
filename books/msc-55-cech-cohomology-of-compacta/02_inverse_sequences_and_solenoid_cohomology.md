# 用柱状覆盖计算螺线群

螺线群中的一点是一串圆坐标，后一坐标经过幂映射必须等于前一坐标。一个基本开邻域只能检查有限多个坐标。由连续的连接映射，检查这些坐标可以改写成只检查其中最高一级。对单个点这是乘积拓扑的性质，对整个有限覆盖还需要紧性才能选出统一的一级。这样就能在某一级圆上计算相应的覆盖神经。

## 有限覆盖可以从一级拉回

设 $(X_n)_{n\ge0}$ 为非空紧 Hausdorff 空间序列，$q_n:X_{n+1}\to X_n$ 为连续满射。对 $m\ge n$ 写 $q_n^m:X_m\to X_n$ 为连接映射的复合，$q_n^n=\operatorname{id}_{X_n}$。定义带乘积子空间拓扑的逆极限

$$
 X=\{(x_n)_{n\ge0}\in\prod_{n\ge0}X_n:q_n(x_{n+1})=x_n\text{ 对每个 }n\},
 \qquad \pi_n:X\to X_n,\quad \pi_n(x)=x_n.
$$

等式条件是闭的，因为 $X_n$ 的对角线闭。用紧空间的乘积仍紧（Tychonoff 定理），得到 $X$ 为紧 Hausdorff。还可同时核对非空和投影满射。固定 $n$ 及 $a\in X_n$，在乘积中加上闭条件 $x_n=a$。给定有限多个连接等式，取 $m\ge n$ 高于它们涉及的下标，利用 $q_n^m$ 满射取 $x_m$ 使 $q_n^m(x_m)=a$，向下定义所有 $x_j=q_j^m(x_m)$（$j\le m$），其余坐标任取。故这些闭条件有有限交性质，在紧乘积中的交非空，说明 $\pi_n$ 满射。[Wendl，*Lectures on Topology*，定理 6.1](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=37)

**引理 2.1（同一级的柱状覆盖）。** 对 $X$ 的任一有限开覆盖 $\mathcal V$，存在 $m\ge0$ 及 $X_m$ 的有限开覆盖 $\mathcal U$，使 $\pi_m^{-1}\mathcal U$ 细化 $\mathcal V$。对每个这样的 $m,\mathcal U$，两个神经 $N(\pi_m^{-1}\mathcal U)$ 与 $N(\mathcal U)$ 按原编号同构。

**证明。** 乘积子空间拓扑的基本开邻域形如 $\bigcap_{j\in J}\pi_j^{-1}(W_j)$，其中 $J$ 有限、$W_j\subset X_j$ 开。取 $m\ge j$ 对每个 $j\in J$，用 $\pi_j=q_j^m\circ\pi_m$ 得

$$
 \bigcap_{j\in J}\pi_j^{-1}(W_j)
 =\pi_m^{-1}\left(\bigcap_{j\in J}(q_j^m)^{-1}(W_j)\right).
$$

括号内在 $X_m$ 开。对每个点，在一个包含它的 $\mathcal V$ 成员中选这样的基本邻域。由紧性，只需有限多个。把这些选出的邻域再统一提到它们所用的最高一级 $m$，就得到有限族 $\pi_m^{-1}(U_i)$ 细化 $\mathcal V$，且覆盖 $X$。因为 $\pi_m$ 满射，$U_i$ 覆盖整个 $X_m$。

对任一组编号，这些原像的交等于原交集的原像。由满射性，在 $X_m$ 上交集非空，当且仅当在 $X$ 上的原像非空。这同时说明没有编号被丢弃，而且原编号识别两个神经的全部单纯形。$\square$

## 从空间的逆向连接得到上同调的直极限

投影 $\pi_n$ 的拉回把每一级的类送到 $X$。由前章的函子性，$\pi_m^*\circ(q_n^m)^*=\pi_n^*$。因此这些拉回给出一个直极限映射。引理 2.1 先保证每个类能从某一级得到，下面还要说明所有在 $X$ 上消失的类已经在某一级消失。

**定理 2.2（满射紧空间序列的连续性）。** 对上述 $X$ 及每个 $k\ge0$，由投影拉回诱导的同态

$$
 \Phi:\varinjlim_{n}\check H^k(X_n;\mathbb Z)\longrightarrow\check H^k(X;\mathbb Z)
$$

是同构，左侧的过渡同态是 $q_n^*$。

**证明。** 任取右侧一个覆盖及其类。由引理 2.1 细化到某个 $\pi_n^{-1}\mathcal U$。该细化上的类经神经同构对应于 $N(\mathcal U)$ 上的类，故来自 $\check H^k(X_n;\mathbb Z)$，证明满射。

为证单射，取左侧一个元素，由第 $n$ 级的 $\alpha$ 代表。再取 $\alpha$ 的代表 $(\mathcal U,a)$，这里 $\mathcal U$ 覆盖 $X_n$，$a\in H^k(N(\mathcal U);\mathbb Z)$。若 $\pi_n^*(\alpha)=0$，由定义 1.4，存在 $\pi_n^{-1}\mathcal U$ 的有限细化 $\mathcal V$，使该类在 $\mathcal V$ 的神经上已为零。再将 $\mathcal V$ 细化为 $\pi_m^{-1}\mathcal W$，并用连接映射的原像提升级数，取 $m\ge n$。若 $W_j\in\mathcal W$ 的原像包含在 $\pi_n^{-1}(U_i)$ 中，则

$$
 \pi_m^{-1}(W_j)\subseteq \pi_m^{-1}\bigl((q_n^m)^{-1}(U_i)\bigr)
 \quad\Longrightarrow\quad W_j\subseteq(q_n^m)^{-1}(U_i).
$$

最后用到 $\pi_m$ 满射。所以 $\mathcal W$ 在第 $m$ 级细化了 $(q_n^m)^{-1}\mathcal U$。按原编号识别神经时，这一细化的上同调映射正是前一步在 $X$ 上把类送到 $N(\pi_m^{-1}\mathcal W)$ 的映射。后者已把类送到零，故 $(q_n^m)^*(\alpha)$ 在 $\check H^k(X_m;\mathbb Z)$ 为零。于是左侧的原代表为零。$\square$

满射性在这里还负责把原像的包含关系送回有限级。对任意连续映射，不同的开集可能在整个目标上相交，却在它的像上没有公共点，拉回神经就会少一个单纯形。

## 圆的幂映射和螺线群

固定整数 $p\ge2$，令 $m_p:S^1\to S^1$ 为 $m_p(z)=z^p$，其中 $S^1=\{z\in\mathbb C:|z|=1\}$。定义 $\Sigma_p$ 为 $X_n=S^1$、$q_n=m_p$ 的逆极限。$m_p$ 满射，因为 $e^{2\pi\mathrm{i}t}$ 的一个原像是 $e^{2\pi\mathrm{i}t/p}$。因此定理 2.2 适用。

**外部输入（圆的自然比较与度数）。** 把圆看成一个零胞腔 $1$ 和一个一胞腔的 CW 复形。神经定义的 Čech 上同调与奇异上同调在此复形上同构，比较与保持胞腔骨架的映射相容。所用版本来自 Wendl 的定理 43.24 及紧随其后的 CW 比较，再用定理 42.8 的胞腔映射自然性。讲义允许任意开覆盖，紧性使有限子覆盖构成共尾族，故与本书的有限覆盖定义相符。$m_p$ 固定零胞腔，因而是胞腔映射。[Wendl，定理 43.24 与后续比较](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=356) [Wendl，定理 42.8](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=338)

圆的整数奇异 $H_1$ 由逆时针绕一周生成，$m_p$ 的度数是 $p$，所以 $(m_p)_*$ 在 $H_1$ 上乘 $p$。因为 $H_0(S^1;\mathbb Z)=\mathbb Z$ 自由，上同调泛系数定理给出自然同构 $H^1(S^1;\mathbb Z)\cong \operatorname{Hom}(H_1(S^1;\mathbb Z),\mathbb Z)$。因此 $m_p^*$ 在一次奇异上同调上也乘 $p$，自然比较把同一个过渡同态带到 Čech 上同调。这些输入只用于计算圆和它的自映射。[Tomczak，*Algebraic Topology* 讲义，第 2.1.1 节幂映射的例](https://math.berkeley.edu/~ltomczak/notes/Mich2022/AlgTop_Notes.pdf#page=24) [Hatcher，定理 3.2 与随后的自然性](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=11)

所以定理 2.2 把求群的问题化为

$$
 \check H^1(\Sigma_p;\mathbb Z)
 \cong \varinjlim\bigl(\mathbb Z\xrightarrow{\times p}\mathbb Z\xrightarrow{\times p}\mathbb Z\longrightarrow\cdots\bigr).
$$

给第 $n$ 级的 $a\in\mathbb Z$ 赋值 $a/p^n$。相邻两级的代表满足 $a/p^n=(pa)/p^{n+1}$，所以得到直极限到有理数加法群的同态。若 $a/p^n=b/p^m$，则在共同级 $N=\max(n,m)$ 有 $p^{N-n}a=p^{N-m}b$，说明原代表在直极限相等。像恰为全体 $a/p^n$。从而

$$
 \check H^1(\Sigma_p;\mathbb Z)\cong\mathbb Z[1/p]
 =\{a/p^n:a\in\mathbb Z,\ n\ge0\}\subset\mathbb Q
$$

作为加法群成立。第 $n$ 个圆的生成元经 $\pi_n^*$ 对应 $1/p^n$。这说明较高一级提供了对较低一级的绕行类作除法的方式。圆上的自然比较用在每一级，螺线群整体的奇异上同调则要另算，见练习 2.5。

## 练习

<div data-mb-exercise="cec02-nonsurjective-nerve">

**2.1。** 取离散空间 $Y=\{a,b,c\}$，令 $X=\{a,c\}$ 通过包含映入 $Y$。覆盖 $\mathcal U=(\{a,b\},\{b,c\})$ 的拉回仍有两个非空成员。写出两个神经并比较它们的零次上同调。

</div>

<div data-mb-exercise="cec02-explicit-cylinder">

**2.2。** 在 $\Sigma_2$ 中令 $U=\{e^{2\pi\mathrm{i}t}:0<t<1/2\}$，$V=\{e^{2\pi\mathrm{i}t}:-1/8<t<1/8\}$。把 $\pi_0^{-1}(U)\cap\pi_2^{-1}(V)$ 写成 $\pi_2^{-1}(W)$，并用一个角区间描述 $W$。

</div>

<div data-mb-exercise="cec02-localization-generators">

**2.3。** 对 $p\ge2$，写出 $\pi_n^*$ 的像在 $\mathbb Z[1/p]$ 中的具体子群。证明这些子群逐级严格增大，因而 $\check H^1(\Sigma_p;\mathbb Z)$ 作为加法群不能由一个元素生成。

</div>

<div data-mb-exercise="cec02-varying-circle-degrees">

**2.4。** 将各级圆之间的幂次改成 $d_n\ge2$，令 $D_0=1$、$D_n=d_0\cdots d_{n-1}$。用 $D_n$ 写出一次 Čech 上同调作为 $\mathbb Q$ 的子群。当幂次从第零级开始交替取 $2,3,2,3,\ldots$ 时，求这个子群。

</div>

<div data-mb-exercise="cec02-singular-comparison">

**2.5。** 对 $p\ge2$，先用圆的路径提升证明 $\Sigma_p$ 的每个带基点回路都在其道路分支内零伦。再用一维 Hurewicz 定理和上同调泛系数定理计算 $H^1_{\mathrm{sing}}(\Sigma_p;\mathbb Z)$，并与其 Čech 一次群比较。

</div>
