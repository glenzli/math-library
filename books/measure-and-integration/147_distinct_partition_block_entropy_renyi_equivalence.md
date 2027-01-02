# 第一百四十七章　分拆宏观观测块的相对熵、Rényi 散度与反向绝对连续性

上一章证明宏观主体块的微观配置律需要一个显式高斯型密度校正，才能近似精确固定部件数与能量后的概率。本章进一步计算信息论散度。原配置空间随参数增长，但密度的一致近似仍可用于计算相对熵及所有固定正阶 Rényi 散度的精确极限，并讨论反向相对熵为无穷的情形。

## 147.1 观测配置密度与协方差矩阵

沿用第145–146章的 Gibbs 模型：$t\downarrow0$、$b\to b_0$ 留在固定紧区间，独立占据变量 $\xi_j$ 的参数为 $p_b(tj)=(1+e^{tj-b})^{-1}$。记 $K=\sum_j\xi_j$、$X=\sum_j j\xi_j$，条件事件 $E_t=\{K=k,X=n\}$，其中心缩放目标

$$
c_t=(\sqrt t(k-\mathbb EK),t^{3/2}(n-\mathbb EX))^T\to0 .
$$

取固定温度区间 $I_t=\{j:u\le tj\le v\}$，$0\le u<v<\infty$，其余索引为 $J_t$。记原观测配置律为 $P_t$、条件观测律为 $Q_t$，中心缩放块变量为 $Y_I$。沿用第146章协方差 $\Sigma_I,\Sigma_J$，记

$$
A=\Sigma_I,\qquad B=\Sigma_J,\qquad S=A+B .
$$

这里的 $A,B$ 是正定的 $2\times2$ 实对称矩阵，与约束事件的记号相区别。以下取充分小的 $t$，使原 Gibbs 模型中的约束事件具有正概率。第146章给出真实条件密度 $Z_t=dQ_t/dP_t$ 满足

$$
\sup_{\mathcal O_t}\left|Z_t-R(Y_I)\right|\to0,\qquad
R(y)=c\exp(-y^TB^{-1}y/2),\quad c=\sqrt{\det S/\det B}.
$$

原概率下 $Y_I\Rightarrow G_A\sim\mathcal N(0,A)$，且 $Z_t$ 一致有界、$\mathbb E_{P_t}Z_t=1$。极限满足 $\mathbb ER(G_A)=1$；$R(g)g_A(g)$ 为 $\mathcal N(0,C)$ 的密度，其中 $C=(A^{-1}+B^{-1})^{-1}$。以下每个散度始终比较同一个 $t$ 下的两种离散配置律，而非将离散律和连续高斯概率直接互作绝对连续密度。

## 147.2 正向相对熵的极限

定义 Kullback–Leibler相对熵（用自然对数）

$$
D_{\rm KL}(Q_t\Vert P_t)=\mathbb E_{P_t}[Z_t\log Z_t],
$$

约定 $0\log0=0$。对于固定 $M$ 使 $0\le Z_t,R\le M$，函数 $z\mapsto z\log z$ 在 $[0,M]$ 上连续，因而一致连续且有界。密度一致逼近使相应两种函数值的期望差趋于零；$R(y)\log R(y)$ 在全平面连续有界，利用原 Gibbs 弱极限得到

$$
D_{\rm KL}(Q_t\Vert P_t)\to\mathbb E[R(G_A)\log R(G_A)] .
$$

由高斯密度校正将右端视为在 $G_C\sim\mathcal N(0,C)$ 下求 $\log R$ 的期望：

$$
\begin{aligned}
\mathbb E_{G_C}\log R(G_C)
&=\log c-\tfrac12\operatorname{Tr}(B^{-1}C)\\
&=\tfrac12\left[\log\frac{\det S}{\det B}
-\operatorname{Tr}(S^{-1}A)\right].
\end{aligned}
$$

最后用第146章 $C=A S^{-1} B$ 及迹的循环性。因此

$$
\boxed{\lim_{t\downarrow0}D_{\rm KL}(Q_t\Vert P_t)
=\frac12\left[\log\frac{\det(A+B)}{\det B}
-\operatorname{Tr}((A+B)^{-1}A)\right].}
$$

这个常数严格正。令 $\lambda_1,\lambda_2>0$ 为 $B^{-1/2} A B^{-1/2}$ 的特征值（不必假设原矩阵可交换），行列式比为 $\prod_i(1+\lambda_i)$，迹为 $\sum_i\lambda_i/(1+\lambda_i)$。标量函数 $\log(1+\lambda)-\lambda/(1+\lambda)$ 在0取0，导数 $\lambda/(1+\lambda)^2>0$ 对 $\lambda>0$ 成立，所以每个贡献正。该正向相对熵不随 $t$ 消失，即使单个固定格点的局部律已经渐近等价。

## 147.3 固定正阶 Rényi 散度与 Hellinger 亲和度

对固定阶数 $\alpha>0$、$\alpha\ne1$，定义

$$
D_\alpha(Q_t\Vert P_t)=\frac1{\alpha-1}\log\mathbb E_{P_t}Z_t^\alpha.
$$

函数 $z^\alpha$ 在同一有界非负区间连续，沿用上一节论证即 $\mathbb E_{P_t}Z_t^\alpha\to\mathbb E R(G_A)^\alpha$。极限严格正且可直接计算：令 $V=B^{-1/2}G_A$，它为协方差 $B^{-1/2}AB^{-1/2}$ 的中心高斯，正交对角化后两个分量独立、方差分别为 $\lambda_i$。一维高斯积分给 $\mathbb Ee^{-\alpha V_i^2/2}=(1+\alpha\lambda_i)^{-1/2}$。所以

$$
\boxed{\lim_{t\downarrow0}\mathbb E_{P_t}Z_t^\alpha
=c^\alpha\det(I+\alpha B^{-1/2}AB^{-1/2})^{-1/2}.}
$$

取对数、除以 $\alpha-1$，得到

$$
\boxed{\lim_{t\downarrow0}D_\alpha(Q_t\Vert P_t)
=\frac1{2(\alpha-1)}
\left[\alpha\log\frac{\det S}{\det B}
-\log\det(I+\alpha B^{-1/2}AB^{-1/2})\right].}
$$

当 $\alpha=1$，右端为 $0/0$；对这个明确的极限公式令 $\alpha\to1$，求导得到上一节的相对熵极限常数。上一节已经独立证明相对熵收敛，故这里无需交换 $t\downarrow0$ 与 $\alpha\to1$ 的两种极限。取 $\alpha=1/2$，亲和度 $\int\sqrt{dQ_t\,dP_t}=\mathbb E_{P_t}\sqrt{Z_t}$ 的极限为
$c^{1/2}\det(I+\tfrac12 B^{-1/2}AB^{-1/2})^{-1/2}$。若把平方 Hellinger 距离定义为1减亲和度，即得其对应极限。改变 Hellinger 距离的归一化常数时需相应调整，不能把它直接等同于总变差。

## 147.4 反向相对熵的无穷情形

前述两种散度均以原产品概率为参照测度，其中 $Q_t$ 对 $P_t$ 自动绝对连续。但反向 $D_{\rm KL}(P_t\Vert Q_t)$ 有限性首先要求 $P_t\ll Q_t$；精确整数约束可能排除部分原本正概率的配置。

例如选观测区间 $[0,v]$，其中 $v>\kappa_0=\int_0^\infty p_{b_0}(x)dx$。由 Riemann 和 $t\mathbb EK\to\kappa_0$，且中心目标假设给 $t(k-\mathbb EK)\to0$，故 $tk\to\kappa_0$。观测区格点数 $|I_t|=\lfloor v/t\rfloor$，对充分小 $t$ 有 $|I_t|>k$。该有限观测区内的全部位置均占据时，观测部件数已经大于整个条件目标 $k$，所以该配置在 $P_t$ 下有严格正概率（有限个严格正 Bernoulli 参数的乘积），在 $Q_t$ 下概率为0。于是对所有充分小 $t$，

$$
D_{\rm KL}(P_t\Vert Q_t)=+\infty.
$$

这与正向相对熵 具有有限极限不矛盾。高斯权重 $R(y)$ 虽处处正，也只是对真实密度 $Z_t$ 的绝对误差一致逼近；极端配置对应的 $R(Y_I)$ 可能极小，无法由此推导密度比在反向对数意义下也接近。该反例适用于满足上述宽度条件的观测区间；未断言所有较短区间的反向散度均为无穷。

## 147.5 有限温度区间并集上的散度极限

第2–3节的推导实际上只依赖三个事实：两个缩放协方差趋到正定极限；原观测块有中心高斯极限；互补块有统一整数局部极限使真实密度收敛到 $R(Y_I)$。因此可以推广到任意固定有限个不交温度区间所组成的区域，以及某些包含无穷尾部的区域，只要观测和互补各含一个固定正长度温度区间（并且缩放协方差有相应积分极限）。

为明确这一最后局部极限条件，若某区域含长度 $\lfloor\ell/t\rfloor$ 的连续索引块，其中 $\ell>0$ 固定、起点温度坐标有界，第145章的移位局部极限证明仍适用。其整数坐标变换 $X'=X-j_0K$ 不受块长度改变；低频估计 $e^{-c(L_t\theta^2+L_t^3\varphi^2)}$ 和高频估计 $e^{-cL_t}$ 是对实际块整数长度 $L_t$ 的估计，因 $L_t\sim\ell/t$，只需改变常数，仍给缩放频率上的可积高斯包络及换元后由 $O(t^{-2}e^{-cL_t})=o(1)$ 控制的高频积分。相应协方差的极限来自积分，故 Fourier 反演与对原中心变量的一致性证明保持不变。原整个随机变量列的高阶矩界对删减子集仍成立，因此这些区域的中心极限定理也按第145章的同一非负项估计得到。因此各块的宽度不必至少为1。

若区域无限，原成功率之和仍有限（固定 $t>0$ 下指数尾可求和），故配置几乎必为有限成功集合，并且独立乘积给整个观测配置的条件密度，与第145章同理。于是前面的散度论证仍然是对整个配置空间的密度积分，而非仅仅某几个统计量的分布比较。下一章将用这些推广的区域散度，分析全条件概率在不同区域间的互信息。

## 147.6 习题

<div data-mb-exercise="ch147-ex01">

由第146章的一致条件密度校正，证明正向相对熵收敛到高斯密度权的相对熵，解释零密度为何不妨碍该收敛。

</div>

<div data-mb-exercise="ch147-ex02">

计算正向相对熵极限常数的矩阵闭式，并用正特征值证明其严格正性。

</div>

<div data-mb-exercise="ch147-ex03">

推导所有固定 $\alpha>0,\alpha\ne1$ 的 Rényi 散度极限、$\alpha=1/2$ 的 Hellinger 亲和度，以及极限公式在 $\alpha\to1$ 时的导数检验。

</div>

<div data-mb-exercise="ch147-ex04">

构造一个固定观测区间，使反向相对熵 在充分小 $t$ 时无穷；解释为什么正向密度的一致绝对误差并不能控制反向相对熵。

</div>

<div data-mb-exercise="ch147-ex05">

说明第145章移位块局部极限如何推广到任意固定正温度宽度，及由此如何对含固定温度块的并区域和互补区域建立同一散度收敛结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十七章)
