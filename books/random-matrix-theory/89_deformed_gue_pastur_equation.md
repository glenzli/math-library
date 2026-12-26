# 第八十九章　确定背景叠加 GUE：变形半圆分布的 Pastur 方程

自由性与矩方法适合有限次矩阵乘积，但对 $D_n+H_n$ 这种带确定背景的矩阵，有时直接求谱的预解式更自然。确定矩阵 $D_n$ 可有任意有界的经验谱，而 $H_n$ 为标准归一化 GUE 噪声。高斯分部积分让预解式的平均对角元与整体迹产生耦合，从而导出一个标量自洽方程。通过上半平面的唯一根与 Stieltjes 反演，可以识别极限谱，不必猜测它是否仍是一个单独的区间。

## 89.1　模型、预解式与方差估计

设 $D_n$ 为确定 Hermitian 矩阵，$\sup_n\|D_n\|_{\mathrm{op}}\le K<\infty$，且经验谱测度
$$
\nu_n=\frac1n\sum_{i=1}^n\delta_{d_i^{(n)}}\Rightarrow\nu
$$
弱收敛到一个确定概率测度。$H_n$ 是归一化 GUE，$A_n=D_n+H_n$。由 GUE 酉共轭不变性，可对每个 $D_n$ 作确定的酉对角化，不改变加上 GUE 后的谱律。因此下文直接假定 $D_n$ 为对角阵，记对角元为 $d_i$。

对 $z=x+i\eta$，$\eta>0$，定义
$$
R=(A_n-zI)^{-1},\qquad m_n(z)=\frac1n\operatorname{Tr}R,\qquad \bar m_n(z)=\mathbb E m_n(z).
$$
按 Hermitian 谱分解有 $\|R\|_{\mathrm{op}}\le1/\eta$，$\operatorname{Im}m_n(z)>0$。

**引理 89.1（迹预解式的行组重抽样界）。** 对固定 $z$，
$$
\mathbb E|m_n(z)-\bar m_n(z)|^2\le\frac{2\pi^2}{n\eta^2}.
\tag{89.1}
$$

**证明。** 将 $H_n$ 的独立上三角实复坐标按上三角行分成 $n$ 组，重抽样第 $i$ 组，并按照 Hermitian 对称性同步重写对应下三角元素。这样的矩阵改动只支撑于第 $i$ 行和第 $i$ 列，秩至多二。对两张 Hermitian 方阵差秩至多 $r$，由 Courant–Fischer 和差矩阵零空间的维数比较可得经验谱累计分布函数差处处至多 $r/n$。具体地，某张矩阵不超过阈值的谱子空间与差矩阵核相交，维数至多少 $r$，另一张矩阵在此子空间上二次型相同，交换两张矩阵即可得界。

对 $f(t)=(t-z)^{-1}$，其在两端趋于零，且 $|f'(t)|=((t-x)^2+\eta^2)^{-1}$，积分为 $\pi/\eta$。对差的累计分布函数做分部积分，得到一次重抽样的迹变换差绝对值至多 $2\pi/(n\eta)$。Efron–Stein 不等式适用于实部和虚部方差之和（即复变量的平方模方差），求和 $n$ 组并乘 $1/2$，得 (89.1)。证毕。

该估计较精细的高斯 Poincaré 预解式方差界更粗，但对固定 $\eta>0$ 已足以让自洽方程中的误差趋零，且证明不依赖确定背景的形状。

## 89.2　高斯分部积分与精确对角方程

**命题 89.2（对角预解式方程）。** 对每个 $i$，
$$
(d_i-z-\bar m_n(z))\,\mathbb E R_{ii}
=1+\mathbb E[(m_n(z)-\bar m_n(z))R_{ii}].
\tag{89.2}
$$

**证明。** 从 $(D_n+H_n-zI)R=I$ 的 $(i,i)$ 条目，
$$
(d_i-z)R_{ii}+\sum_j(H_n)_{ij}R_{ji}=1.
$$
对高斯项作分部积分。对 $i<j$，写 $H_{ij}=u+iv,H_{ji}=u-iv$，其中 $u,v$ 独立实正态、方差各为 $1/(2n)$。因此
$$
\mathbb E[H_{ij}R_{ji}]=\frac1{2n}\mathbb E[(\partial_u+i\partial_v)R_{ji}].
$$
逆矩阵微分为 $\partial R=-R(\partial H)R$。而 $(\partial_u+i\partial_v)H=2E_{ji}$，于是导数为 $-2(R E_{ji}R)_{ji}=-2R_{jj}R_{ii}$。若 $i>j$，用同一对实坐标的共轭组合，仍给 $-n^{-1}\mathbb E R_{jj}R_{ii}$；若 $i=j$，实对角元方差 $1/n$，一次普通导数同样给该结果。分部积分合法，因为固定 $\eta>0$ 时预解式及这些一阶导数一致有界，且高斯密度有指数尾。故
$$
\sum_j\mathbb E[H_{ij}R_{ji}]=-\mathbb E[m_n(z)R_{ii}].
$$
代回原矩阵方程并分出 $m_n$ 的期望，得到 (89.2)。证毕。

**推论 89.3（平均迹的近似自洽式）。** 对固定 $\eta>0$，
$$
\bar m_n(z)=\int_{\mathbb R}\frac{d\nu_n(d)}{d-z-\bar m_n(z)}+O_\eta(n^{-1/2}).
\tag{89.3}
$$

**证明。** (89.1) 与 $|R_{ii}|\le1/\eta$ 配合 Cauchy–Schwarz，(89.2) 右端的误差项绝对值至多 $\sqrt2\pi/(\sqrt n\,\eta^2)$。因 $d_i$ 实且 $\operatorname{Im}\bar m_n(z)>0$，分母 $d_i-z-\bar m_n(z)$ 的模至少 $\eta$。故除以分母并对 $i$ 平均即可得 (89.3)，误差可具体取 $\sqrt2\pi/(\sqrt n\,\eta^3)$。证毕。

## 89.3　唯一定义极限变形谱的上半平面方程

**定理 89.4（Pastur 方程与整体谱收敛）。** 在上述假设下，对每个上半平面 $z$ 有唯一 $m(z)\in\mathbb C_+$ 满足
$$
m(z)=\int_{\mathbb R}\frac{d\nu(d)}{d-z-m(z)}.
\tag{89.4}
$$
它是某个确定概率测度 $\mu$ 的 Stieltjes 变换，且 $A_n$ 的经验谱依概率弱收敛到 $\mu$，即由确定背景 $\nu$ 得到的变形半圆分布。

**证明。** 首先证明点态收敛与唯一性。固定 $z$，由 $|\bar m_n(z)|\le1/\eta$，每个子序列都有收敛的进一步子序列，其极限 $m$ 的虚部非负。式 (89.3) 中的积分核在分母模至少 $\eta$ 的区域对 $\bar m_n$ 一致 Lipschitz（常数 $1/\eta^2$），再用 $\nu_n\Rightarrow\nu$ 对连续有界的 $d\mapsto(d-z-m)^{-1}$，推出任何子列极限满足 (89.4)。取虚部知
$$
\operatorname{Im}m=(\eta+\operatorname{Im}m)\int|d-z-m|^{-2}\,d\nu(d)>0
$$
因为 $\nu$ 为概率测度，故每一解均在上半平面，且其平方倒数积分严格小于一。

若 $m_1,m_2\in\mathbb C_+$ 都满足 (89.4)，将二式相减得
$$
m_1-m_2=(m_1-m_2)\int\frac{d\nu(d)}{(d-z-m_1)(d-z-m_2)}.
$$
积分的模由 Cauchy–Schwarz 估计为两个平方倒数积分的几何平均，严格小于一，所以必有 $m_1=m_2$。因此全部 $\bar m_n(z)$ 收敛到唯一解 $m(z)$；由 (89.1)，$m_n(z)\to m(z)$ 在 $L^2$ 中成立。

其次证明它确是一个概率测度的变换。记 $\mu_n$ 为 $A_n$ 的经验谱测度。由于 $\mathbb E n^{-1}\operatorname{Tr}A_n^2=n^{-1}\operatorname{Tr}D_n^2+1\le K^2+1$，期待测度 $\mathbb E\mu_n$ 的二阶矩有统一上界，故紧性成立。任意弱收敛子列的概率极限测度之 Stieltjes 变换等于 $m(z)$，因为预解式测试函数连续有界而其期望已经点态收敛。Stieltjes 反演确定概率测度，故各子列极限相同，记为 $\mu$，并且 $m=m_\mu$。

最后把随机的预解式收敛转移到谱测度。对连续紧支撑实函数 $f$，令 $P_\eta$ 是实 Poisson 核 $\eta/[\pi(t^2+\eta^2)]$。Fubini 给
$$
\int(P_\eta*f)(t)\,d\mu_n(t)=\frac1\pi\int f(x)\operatorname{Im}m_n(x+i\eta)\,dx.
$$
对固定 $\eta>0$，右端依 $L^2$ 点态收敛及上界 $|m_n|,|m|\le1/\eta$，由支配收敛可知积分差的 $L^1$ 范数趋零。再令 $\eta\downarrow0$，连续紧支撑函数的 Poisson 卷积一致趋向原函数（利用一致连续性控制 $|t|\le\delta$ 的卷积差，再由 Poisson 核尾质量趋零控制其余部分）。因此 $\int f\,d\mu_n\to\int f\,d\mu$ 在 $L^1$ 中成立。对任意有界连续函数，以紧支撑截断逼近，盘外期待质量至多 $(K^2+1)/R^2$，$\mu$ 同样有有界二阶矩（由弱收敛与截断二阶矩）。故仍有经验积分的依概率收敛。用可数稠密连续测试族与上述谱尾控制得弱拓扑中的依概率收敛。证毕。

若 $\nu=\delta_a$，(89.4) 化为 $m=(a-z-m)^{-1}$，即标准半圆律 Stieltjes 变换在平移 $z-a$ 后的方程，恢复以 $a$ 为中心、半径二的半圆律。一般 $\nu$ 的质量分布可使 (89.4) 的谱支撑出现不同区间；唯一上半平面解并不意味着支撑必为一个区间。

## 习题

[查看本章题解](SOLUTIONS.md#第八十九章)

<div data-mb-exercise="ch89-ex01">

**习题 89.1。** 对 $D_n=aI$ 的确定背景，将 (89.4) 化为二次方程，指出如何从上半平面条件与 $m(z)\sim-1/z$ 的无穷远条件选根，并求极限测度。

</div>

<div data-mb-exercise="ch89-ex02">

**习题 89.2。** 设 $\nu=\frac12(\delta_{-a}+\delta_a)$，$a\ge0$，将 (89.4) 整理为一个关于 $m,z$ 的有理式（或多项式）。证明 $z=i\eta$ 时唯一解为纯虚数 $iv_\eta$，并给出 $v_\eta$ 满足的实方程。

</div>

<div data-mb-exercise="ch89-ex03">

**习题 89.3。** 设 $m$ 为 (89.4) 的上半平面解，仅用取虚部和 Cauchy–Schwarz 证明 $|m|\le\sqrt{\operatorname{Im}m/(\eta+\operatorname{Im}m)}<1$，并解释这与普遍的预解式界 $1/\eta$ 的不同。

</div>

<div data-mb-exercise="ch89-ex04">

**习题 89.4。** 若同一模型中 $D_n$ 的经验谱第二矩收敛为 $b$，直接展开归一化 $\operatorname{Tr}(D_n+H_n)^2$ 的期待，给出二阶矩的有限尺寸表达及其极限。

</div>

<div data-mb-exercise="ch89-ex05">

**习题 89.5。** 对固定 $z$，检查推论 89.3 中的具体误差常数 $\sqrt2\pi/(\sqrt n\,\eta^3)$ 的来源。说明当 $\eta$ 随 $n$ 下降时，为何这个误差估计未必仍然收敛到零。

</div>
