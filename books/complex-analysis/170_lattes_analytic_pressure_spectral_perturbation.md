# 第一百七十章 Lattès 观测的解析谱压力与累积量生成函数

第168–169章得到 Lipschitz 观测的中心极限定理及零方差的精确周期判据。对于小概率大幅偏差，需要控制指数矩，而不只是二阶矩。由于 Lattès 的逆像配对使转移算子在 Lipschitz 函数空间具有直接的谱隙，我们可以对指数加权的转移算子作小复参数微扰，构造解析的对数矩生成率。本章给出完整谱分离和有限时刻指数矩的解析近似，为下一章中偏差和局部大偏差准备。

## 170.1 Lipschitz 空间的明确谱隙

沿用 $X=\mathbb P^1$ 带平坦商距离 $d_Q$、$T=R_c$、$\rho=|c|^{-1}<1$、平衡概率 $\mu$，$P$ 为计重逆像平均，$Uf=f\circ T$。取复 Banach 空间 $\mathcal B=\operatorname{Lip}(X;\mathbb C)$、范数

$$
\|g\|_{\mathcal B}=\|g\|_\infty+\operatorname{Lip}(g).
$$

该空间完备：范数 Cauchy 给一致极限，且差函数的 Lipschitz 界在点态极限下保留，从而范数收敛。常数与均值零子空间构成直和，定义 $\Pi g=\mu(g)1$、$P_0=P-\Pi$。由于 $P1=1$、$\mu(Pg)=\mu(g)$，有 $\Pi P=P\Pi=\Pi$，所以 $P_0\Pi=\Pi P_0=0$。第167章的逆像配对对复函数同样成立（使用复绝对值的三角不等式），给

$$
\|P^kg-\mu(g)\|_\infty\le D_QL_g\rho^k,\quad
\operatorname{Lip}(P^kg)\le L_g\rho^k .
$$

因此对 $k\ge1$，$P_0^k=P^k-\Pi$ 且 $\|P_0^k g\|_{\mathcal B}\le (D_Q+1)\rho^k\|g\|_{\mathcal B}$。在均值零子空间，谱半径至多 $\rho$，这也可不用谱半径公式而直接构造预解：对于 $|\zeta|>\rho$，级数 $(\zeta-P_0)^{-1}=\sum_{k\ge0}\zeta^{-k-1}P_0^k$ 在算子范数绝对收敛，乘算子相消得逆。故原 $P$ 的谱包含于 $\{1\}\cup\{|\zeta|\le\rho\}$，点 $1$ 孤立且对应秩一投影 $\Pi$。对 $|\zeta|>\rho$、$\zeta\ne1$，准确预解为

$$
(\zeta-P)^{-1}=(\zeta-1)^{-1}\Pi
+(\zeta-P_0)^{-1}(I-\Pi).
$$

这里没有宣称转移算子在 Lipschitz 空间紧；谱隙由显式幂次收缩得到即可。

## 170.2 指数加权算子与小复参数谱分离

设 $f$ 是实 Lipschitz 观测并中心化 $\mu(f)=0$，定义

$$
P_z g=P(e^{zf}g),\qquad z\in\mathbb C.
$$

因为 $\mathcal B$ 是 Banach 代数，$\|gh\|_{\mathcal B}\le\|g\|_{\mathcal B}\|h\|_{\mathcal B}$（直接使用 Lipschitz 乘积估计），所以 $e^{zf}=\sum_{m\ge0}z^mf^m/m!$ 在该空间整解析，进而 $P_z$ 在有界算子范数中整解析且 $P_z\to P$ 当 $z\to0$。

选 $\rho<r<1$，再选 $0<\epsilon<1-r$，使两个闭圆盘 $|\zeta|\le r$ 与 $|\zeta-1|\le\epsilon$ 不相交。在两个圆周及其外部的有界闭补集上，原预解一致有界（前节显式式子或连续性及紧性）；对足够大的 $|\zeta|$，原算子和小扰动算子的预解均由 Neumann 级数给出。因此当 $|z|\le a$、$a>0$ 足够小，利用

$$
\zeta-P_z=[I-(P_z-P)(\zeta-P)^{-1}](\zeta-P)
$$

及 Neumann 级数，得到这些圆周和两个圆盘外部全都属于 $P_z$ 的预解集，且两个圆周上的预解算子范数对 $z$ 一致有界。因此谱仍被这两个互不相交的圆盘包含。

这里使用复 Banach 空间有界算子的标准 Riesz 谱投影及 Cauchy 积分函数演算（围住分离谱部分的预解积分给与算子交换的投影，幂算子可对围住全谱的轮廓作积分）。令

$$
\Pi_z=\frac1{2\pi i}\int_{|\zeta-1|=\epsilon}
(\zeta-P_z)^{-1}\,d\zeta .
$$

由预解的 Neumann 表达式，$\Pi_z$ 关于 $z$ 解析，且 $\Pi_0=\Pi$。缩小 $a$ 使 $\|\Pi_z-\Pi\|<1$。两投影的像同维：若 $v\in\operatorname{Ran}\Pi_z$ 且 $\Pi v=0$，则 $\|v\|=\|(\Pi_z-\Pi)v\|<\|v\|$ 除非为零，故 $\Pi$ 在该像上单射；反向 $\Pi_z$ 在 $\operatorname{Ran}\Pi$ 上单射同理。所以 $\Pi_z$ 的像为一维。

令 $u_z=\Pi_z1$，$\mu(u_z)$ 在 $z=0$ 为一，缩小邻域可令它非零。定义 $h_z=u_z/\mu(u_z)$，则 $P_z h_z=\lambda(z)h_z$，其中 $\lambda(z)=\mu(P_z h_z)$ 解析且 $\lambda(0)=1$。谱投影理论和一维性说明在靠近 $1$ 的圆盘中只有这个简单谱值，其他谱落于 $|\zeta|\le r$ 之内（圆周自身在预解集）。再缩小邻域可以保证 $|\lambda(z)|>r$ 且 $\inf_{|z|\le a}|\lambda(z)|>r$。Cauchy 幂演算给

$$
P_z^N=\lambda(z)^N\Pi_z+
\frac1{2\pi i}\int_{|\zeta|=r}
\zeta^N(\zeta-P_z)^{-1}\,d\zeta .
$$

从一致预解界得到第二项算子范数不超过 $C r^N$，其中 $C$ 与 $N,z$ 无关。以上论证只使用局部小参数摄动，不假定任意大的加权参数仍保持同一个谱隙。

## 170.3 从加权算子到正向轨道指数矩

设 $S_Nf=\sum_{j=0}^{N-1}U^j f$，$M_N(z)=\mu(e^{zS_Nf})$。利用转移算子的基本恒等式 $P(g\cdot Uh)=(Pg)h$（因每个计重逆像的 $Uh$ 值恒为目标的 $h$），归纳可得

$$
P_z^N g=P^N(e^{zS_Nf}g).
$$

例如迭代下一步时用 $P^N(v\cdot U^Nw)=(P^Nv)w$（反复应用基本恒等式），即可把因子 $e^{zf}$ 提入并成为 $e^{zU^N f}$，与之前指数相乘成 $e^{zS_{N+1}f}$。$\mu(P^N v)=\mu(v)$ 给 $M_N(z)=\mu(P_z^N1)$。

因此第2节谱分解给

$$
M_N(z)=\lambda(z)^N A(z)+R_N(z),\qquad
A(z)=\mu(\Pi_z1),\quad |R_N(z)|\le C' r^N .
$$

$A$ 解析、$A(0)=1$，而 $R_N$ 亦整局部解析且上述界统一。令 $r_1=\inf_{|z|\le a}|\lambda(z)|>r$，并缩小 $a$ 使 $|A(z)|\ge1/2$、$\lambda(z),A(z)$ 都在一附近的无零邻域。则

$$
M_N(z)=\lambda(z)^N A(z)(1+O((r/r_1)^N))
$$

对小闭复圆盘一致成立。在规范 $z=0$ 的对数支下，令

$$
\Lambda(z)=\log\lambda(z),\quad B(z)=\log A(z).
$$

对充分大 $N$，最后因子在一附近也有解析对数，因此在小圆盘中

$$
\boxed{\log M_N(z)=N\Lambda(z)+B(z)+O(\vartheta^N),
\qquad 0<\vartheta=r/r_1<1.}
$$

这里误差本身是解析函数，在该闭圆盘统一控制，故在任一稍小圆盘上由 Cauchy 导数估计，其任意固定阶导数也为 $O(\vartheta^N)$（常数依赖阶数及两个圆盘间距离）。规范化时 $M_N(0)=1$，且 $\Lambda(0)=B(0)=0$，故这些对数与原指数矩在零处取零的局部分支一致。对于实 $z$ 足够小，$\lambda(z)$ 为实（算子保持实函数且简单谱支），由连续性为正，$A(z)>0$ 同理；因此该 $\Lambda$ 就是通常实对数指数矩的极限率，不存在分支选择问题。

## 170.4 首两阶累积量与非退化曲率

对于任意有限 $N$，$f$ 有界故 $M_N$ 可在零附近逐次求导，且

$$
(\log M_N)'(0)=\mathbb E S_Nf=0,\qquad
(\log M_N)''(0)=\operatorname{Var}(S_Nf).
$$

由第3节导数估计，除以 $N$ 并令 $N\to\infty$，结合第168章渐近方差，

$$
\boxed{\Lambda'(0)=0,\qquad\Lambda''(0)=\sigma^2.}
$$

故对实或复小参数

$$
\Lambda(z)=\tfrac12\sigma^2z^2+O(|z|^3).
$$

更高阶导数同样满足
$\lim_{N\to\infty}N^{-1}(\log M_N)^{(j)}(0)=\Lambda^{(j)}(0)$，
这些是归一化累积量的极限；本章未断言高阶累积量具有特定符号。

若 $\sigma^2>0$，实解析性保证在某个开区间 $(-a_1,a_1)$ 上 $\Lambda''(t)>0$，因此斜率 $\Lambda'(t)$ 严格递增，在零附近给一个实解析的局部逆函数。该正曲率将用于构造倾斜分布的局部偏差率。

若 $\sigma^2=0$，第169章已经证明中心化 $f=g\circ T-g$ 点态成立，$g$ Lipschitz 有界。因此 $S_N f=U^Ng-g$ 一致有界，对每个实 $t$ 的指数矩有 $e^{-2|t|\|g\|_\infty}\le M_N(t)\le e^{2|t|\|g\|_\infty}$。故 $\Lambda(t)=0$ 对所有足够小的实 $t$ 成立，解析性给小复邻域内 $\Lambda$ 恒零。这不是仅有二阶项消失而保留未知高阶主项；在零方差情形，完整余边界结构使所有长时归一累积量都消失。

## 170.5 实指数倾斜下的均值与方差

对于小实参数 $t$，定义有限轨道的倾斜概率

$$
d\mu_{N,t}=\frac{e^{tS_N f}}{M_N(t)}d\mu.
$$

注意它是依赖轨道长度 $N$ 的概率，一般不必为 $T$ 的不变概率。由有界 $f$ 的指数矩求导，

$$
\mathbb E_{N,t}S_N f=(\log M_N)'(t),\qquad
\operatorname{Var}_{N,t}(S_N f)=(\log M_N)''(t).
$$

故第3节在较小实闭区间上的一致解析导数估计给出

$$
\begin{aligned}
\mathbb E_{N,t}S_N f&=N\Lambda'(t)+B'(t)+O(\vartheta^N),\\
\operatorname{Var}_{N,t}(S_N f)&=N\Lambda''(t)+B''(t)+O(\vartheta^N).
\end{aligned}
$$

特别 $S_N f/N$ 在倾斜概率下围绕 $\Lambda'(t)$ 的均方误差为 $O(1/N)$（偏差 $O(1/N)$、方差 $O(1/N)$），且在固定较小参数区间一致。这提供了从指数矩上界过渡到偏差概率下界所需要的真实概率集中，而无须把解析压力仅作为形式 Legendre 变换操作。

## 习题

<div data-mb-exercise="ch170-ex01">

证明 Lipschitz Banach 空间上的均值零算子幂界、谱隙和显式预解分解。

</div>

<div data-mb-exercise="ch170-ex02">

证明加权转移算子的整解析性及小复参数下的 Riesz 投影秩一保持，导出其余谱的统一幂误差。

</div>

<div data-mb-exercise="ch170-ex03">

证明加权转移幂等于加权正向轨道指数矩的关系，导出解析对数矩生成率及固定阶导数的统一误差。

</div>

<div data-mb-exercise="ch170-ex04">

由累积量极限证明 $\Lambda'(0)=0$ 和 $\Lambda''(0)=\sigma^2$，说明正方差的局部严格凸性及零方差时的完全退化。

</div>

<div data-mb-exercise="ch170-ex05">

推导有限轨道指数倾斜概率的均值和方差，给倾斜轨道平均的统一均方集中估计。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十章)
