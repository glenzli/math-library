# 第三十七章　质量按环长的平方倒数缩小，根的位置如何趋于连续圆周上的随机点

有限环的根数平均约为 $N\sqrt t/2$，但这只在尺度分离充分时才是好的估计。让 $t$ 随环长缩小到 $t=\alpha^2/N^2$，根的数目就停留在有限的数量级。上一章的 Chebyshev 公式和间距组合权在这个尺度互相补充：总根数具有显式生成函数，而按圆周长度归一化的根间距具有一个连续概率密度。最后还会从离散 Green 函数得到相同点过程的相关核。

## 37.1　总根数的非退化极限

固定实数 $\alpha>0$，令
$$
 t_N=\alpha^2/N^2,\qquad
 \theta_N=2\operatorname{arsinh}(\alpha/(2N)),
$$
故 $t_N=2(\cosh\theta_N-1)$，且 $N\theta_N\to\alpha$。取环顶点 $i$ 为连续单位圆周 $\mathbb T=\mathbb R/\mathbb Z$ 上的点 $i/N$，根数记为 $K_N$。

**定理 37.1（根数极限）。** $K_N$ 在分布上收敛到取正整数值的变量 $K_\alpha$，其概率为
$$
 \mathbb P(K_\alpha=k)=
       \frac{\alpha^{2k}}{(2k)!(\cosh\alpha-1)},\qquad k\ge1.
 \tag{37.1}
$$
其概率生成函数及首二矩为
$$
 \begin{aligned}
 G_\alpha(z)&=\frac{\cosh(\alpha\sqrt z)-1}{\cosh\alpha-1},\quad z\ge0,\\
 \mathbb E K_\alpha&=\frac{\alpha}{2}\coth(\alpha/2),\\
 \operatorname{Var}(K_\alpha)&=
 \frac{\alpha}{4}\coth(\alpha/2)
 -\frac{\alpha^2}{8}\operatorname{csch}^2(\alpha/2).
 \end{aligned}
 \tag{37.2}
$$

**证明。** 对固定 $k$，(36.4) 中的二项式系数有首项 $N^{2k-1}/(2k-1)!$，故
$$
 t_N^k A_{N,k}\longrightarrow \frac{\alpha^{2k}}{k(2k-1)!}
 =\frac{2\alpha^{2k}}{(2k)!}.
$$
由 $Z_N(t_N)=2(\cosh(N\theta_N)-1)\to2(\cosh\alpha-1)$，得逐点概率收敛到 (37.1)。右端所有概率求和恰等于一；先取有限的 $k$ 区间使极限概率的尾和小，再由有限项收敛控制有限环尾概率，故得到分布收敛，甚至整个整数概率质量函数在总变差下收敛。展开 $\cosh$ 即得生成函数。

矩公式可由 $G_\alpha$ 求导，或者将 $\alpha^{2k}$ 看作指数族：$\frac\alpha2\frac d{d\alpha}\log(\cosh\alpha-1)$ 是均值，对均值再次使用 $\frac\alpha2\frac d{d\alpha}$ 是方差，逐项求导由指数级数局部一致收敛合法。化简即得 (37.2)。另外，任意固定 $z>1$，有限环的 $\mathbb E z^{K_N}=Z_N(zt_N)/Z_N(t_N)$ 由 (36.8) 收敛到 $G_\alpha(z)<\infty$，因此所有固定阶矩也收敛。证毕。

另一种解释是取 $Y\sim\operatorname{Poisson}(\alpha)$，条件于 $Y$ 为正偶数，则 $Y/2$ 具有 (37.1)。零项不能保留，因为有限环始终存在根。$\alpha\downarrow0$ 时几乎所有质量集中于一个根；$\alpha\to\infty$ 时均值和方差分别渐近 $\alpha/2,\alpha/4$，和无限一维晶格的小质量首项相接，但这里先取了临界缩放。

## 37.2　根的间距趋于 Dirichlet 分布

给定 $K_N=k$，从所有根中均匀选标记根 $U_N$，按上一章约定从它逆时针读取间距 $D^{(N)}$。显然 $D^{(N)}/N$ 是总和为一的向量。

**定理 37.2（连续圆周根过程的间距构造）。** 对每个固定的 $k\ge1$，条件于 $K_N=k$，
$$
 (U_N/N,D^{(N)}/N)\Longrightarrow (U,P),
 \tag{37.3}
$$
其中 $U$ 为圆周均匀变量，$P$ 为 Dirichlet$(2,\dots,2)$ 随机向量，且二者独立。对 $k=1$ 约定 $P=(1)$。对 $k\ge2$，在单纯形 $p_j>0,\ \sum p_j=1$ 上以 $dp_1\cdots dp_{k-1}$ 作参考测度，其密度为
$$
 (2k-1)!\prod_{j=1}^k p_j.
 \tag{37.4}
$$

**证明。** 按上一章尾部的混合表示，条件分布可用同一个 Dirichlet 向量 $P$，再令 $X^{(N)}$ 在给定 $P$ 后为 $M=N-k$ 次分类试验的计数而构造，$D_j^{(N)}=1+X_j^{(N)}$。由条件均值和方差，
$$
 \mathbb E\big[(X_j^{(N)}/M-P_j)^2\mid P\big]=P_j(1-P_j)/M\le1/(4M)
$$
（只需充分大 $N$ 使 $M>0$）。取期望即得 $X_j^{(N)}/M$ 向 $P_j$ 的均方收敛，再用 $D^{(N)}_j/N=1/N+(M/N)(X_j^{(N)}/M)$ 得间距收敛。$U_N$ 与间距独立且在 $N$ 个网格点均匀，可独立地取 $U_N=\lfloor NU\rfloor$，则 $U_N/N$ 几乎必然收敛于 $U$。式 (37.4) 是 Dirichlet 分布的归一化密度，归一化常数由单纯形 Beta 积分得 $\Gamma(2k)/\Gamma(2)^k=(2k-1)!$。证毕。

定义随机计数测度 $\Xi_N=\sum_{i\in R_N}\delta_{i/N}$。连续圆周上的极限 $\Xi_\alpha$ 可按如下方式构造：首先取 $K_\alpha$，然后给定 $K_\alpha=k$ 取独立的 $(U,P)$，并将原点标记根及后续 $k-1$ 个部分和置于圆周，
$$
 \Xi_\alpha=\sum_{j=0}^{k-1}\delta_{U+\sum_{i=1}^{j}P_i\pmod{1}} .
 \tag{37.5}
$$
这些点几乎必然不同，因为各个间距几乎必然严格正。对固定 $k$，上述从 $(U,P)$ 到计数测度的映射在圆周拓扑及测度的弱拓扑下连续：任意连续测试函数的积分是有限和。于是 (37.3) 给条件弱极限。再用 (37.1) 和根数尾的统一控制，对任意有界连续的测度泛函先只加有限 $k$，再放大截断，证明 $\Xi_N\Rightarrow\Xi_\alpha$。特别地极限不是具有独立均匀点的条件点过程：当 $k=2$，从标记根到另一根的方向间距为 Beta$(2,2)$，密度 $6p(1-p)$，而均匀独立点的相同距离是均匀分布。根的位置存在排斥。

## 37.3　周期 Green 函数和连续相关核

同一极限也可从第三十四章的根集行列式边际取得。定义离散相关核
$$
 Q_N=t_N(L_N+t_N I)^{-1}.
$$
对任意两点，令 $d=(i-j)\bmod N$、$0\le d<N$。在整数直线上，质量 $t_N$ 的 Green 函数为
$$
 g(n)=\frac{e^{-\theta_N |n|}}{2\sinh\theta_N}.
$$
直接代入差分算子可验证，$n\ne0$ 处消去，而 $n=0$ 处得到 $[(t_N+2)-2e^{-\theta_N}]/(2\sinh\theta_N)=1$。将 $g$ 对 $N$ 周期化，指数收敛的级数可以逐项施加算子，给环上的逆矩阵。两侧几何级数求和得
$$
 (Q_N)_{ij}=
 \frac{t_N}{2\sinh\theta_N}
 \frac{e^{-\theta_N d}+e^{-\theta_N(N-d)}}{1-e^{-N\theta_N}}.
 \tag{37.6}
$$
该式在 $d=0$ 时也成立，因为原点项只计一次。令 $h=\min(|x-y|,1-|x-y|)$ 为圆周距离（坐标取 $[0,1)$），则连续核为
$$
 Q_\alpha(x,y)=
 \frac{\alpha}{2}\,
 \frac{\cosh[\alpha(1/2-h)]}{\sinh(\alpha/2)}.
 \tag{37.7}
$$
由 $Nt_N/(2\sinh\theta_N)\to\alpha/2$、$N\theta_N\to\alpha$，可在全部网格点对上得到一致收敛
$$
 \sup_{i,j}|N(Q_N)_{ij}-Q_\alpha(i/N,j/N)|\longrightarrow0 .
 \tag{37.8}
$$
这里的 $N$ 因子不可丢掉：离散核是相对计数测度的，而连续核是相对单位圆周长度的。

**定理 37.3（连续根过程的相关密度）。** 对每个 $m\ge1$，任意连续 $\varphi:\mathbb T^m\to\mathbb R$，
$$
 \mathbb E\!\sum_{x_1,\dots,x_m\in\Xi_\alpha}^{\ne}\!
        \varphi(x_1,\dots,x_m)
 = \int_{\mathbb T^m}\varphi(x_1,\dots,x_m)
       \det[Q_\alpha(x_a,x_b)]_{a,b=1}^m\,dx_1\cdots dx_m .
 \tag{37.9}
$$
左端的和按有序互异点计数。

**证明。** 第三十四章已证明离散根集的包含概率为对应的核子行列式。故有限网格的左端期望等于
$$
 N^{-m}\sum_{i_1,\dots,i_m}
 \varphi(i_1/N,\dots,i_m/N)
 \det[N(Q_N)_{i_a i_b}]_{a,b=1}^m .
$$
这里可把求和扩展到重复指标，因为那时矩阵有重复行和列，行列式为零。式 (37.8) 给行列式一致收敛，且连续核及测试函数在紧圆周上连续，Riemann 和收敛到右端。另一方面，条件于固定的根数 $k$，由 (37.3) 对 $k$ 个按圆周累加的点直接应用连续映射，有限个有序互异标签的函数和的期望也收敛。不同标签因连续极限间距严格正而对应不同点。对根数大于 $k_0$ 的部分，函数和绝对值不超过 $\|\varphi\|_\infty K_N^m$；第一节给统一指数矩界，可令 $k_0\to\infty$ 控制余量。于是条件期望的极限也就是 (37.9) 左端，得到结论。证毕。

可把 (37.9) 称为行列式点过程的相关函数刻画，无需先假设连续点过程存在。事实上用圆周 Fourier 基展开 (37.7)，核的本征值为 $\alpha^2/(\alpha^2+4\pi^2 j^2)$，$j\in\mathbb Z$。例如将 (37.7) 写成 $\frac\alpha2\sum_{n\in\mathbb Z}e^{-\alpha|x-y+n|}$，对周期函数的 Fourier 系数等于直线上指数函数的 Fourier 积分，从而得出这些本征值。它们在 $[0,1]$ 内且总和有限，零频本征值恒为一，和根数必为正相容。由至多两点的相关函数还得平均点数 $Q_\alpha(x,x)=\frac\alpha2\coth(\alpha/2)$，与 (37.2) 完全相同。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 从 (37.1) 求 $\alpha\downarrow0$ 时 $\mathbb P(K_\alpha=2)$ 的首项，并说明对比固定 $N$ 的小质量展开哪一项尺度相吻合。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 条件于极限根数 $k=3$ 时求第一个间距的密度、均值、方差，以及它与第二个间距的协方差。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 用 (37.7) 求两点相关密度 $\rho_2(x,y)$，核对当 $h\downarrow0$ 时首阶系数为 $\alpha^3\coth(\alpha/2)/2$。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 对核 (37.7) 直接计算 $\int_{\mathbb T}Q_\alpha(0,y)dy$ 与 $\int_{\mathbb T}|Q_\alpha(0,y)|^2dy$；由 (37.9) 的一、二阶式求根数方差，与生成函数公式核对。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 若 $t_N>0$ 但 $N^2t_N\to0$，证明连续网格根过程收敛为圆周上的一个均匀随机点；说明为何直接将 $\alpha=0$ 代入 (37.1) 的分母不合适。

</div>
