# 第六十三章　高温 Laguerre 从 MP 到零点：为什么均值并不随之消失

高温 Hermite 在参数最小的端点，通过缩放得到标准正态。而非负的 Laguerre 谱在参数很小时有另一种现象：大量很小的谱值与少数很大的谱值可以同时出现。它的均值始终保持一，但整个概率测度仍可弱收敛到零点。本章先用三个精确矩说明这种分离，再用分数次矩证明它确实发生。

## 63.1　第三矩开始看见路径权的依赖

记 $\nu_{\alpha,\gamma}$ 为上章的高温极限，$h_k=h_k(\alpha,\gamma)$。固定 $u$ 时令 $a=1-u$、$b=\gamma-u$、$s=a+b$。由 (62.1)，停留权 $A_i=X_i+Y_{i-1}$ 具有共同尺度的 Gamma 和分布，均值为 $s$，方差为 $s/\alpha$；边权平方 $C_i^2=X_iY_i$ 的均值为 $ab$。

**命题 63.1（三个谱矩）。** 对 $0<\gamma\le1$、$\alpha>0$，
$$
h_1=1,\qquad h_2=1+\gamma+\alpha^{-1},
\qquad h_3=1+3\gamma+\gamma^2+3(1+\gamma)\alpha^{-1}+2\alpha^{-2}.
\tag{63.1}
$$

**证明。** 一步回路只能停留，给局部矩 $s$；两步回路给 $\mathbb E A_0^2+2\mathbb E C_0^2=s^2+s/\alpha+2ab$。三步回路可以停三次，也可以在相邻边上去回各一次、在该边的一个端点停一次。对给定起点，右侧回路给 $C_0^2(2A_0+A_1)$，左侧给 $C_{-1}^2(2A_0+A_{-1})$。因为此处
$$
\mathbb E(C_0^2 A_0)=ab(s+1/\alpha)
=\mathbb E(C_0^2 A_1),
$$
其中第一式用 $\mathbb E X_0^2=a^2+a/\alpha$，第二式用 $\mathbb E Y_0^2=b^2+b/\alpha$，两侧各有三个路径贡献相同的期望。又停留权的三阶矩为 $s^3+3s^2/\alpha+2s/\alpha^2$。所以局部三阶矩为
$$
s^3+6ab s+\frac3\alpha(s^2+2ab)+\frac{2s}{\alpha^2}.
$$
将 $u\in[0,\gamma]$ 作均匀平均。写 $w=u-\gamma/2$，则 $s=1-2w$，且 $ab=\gamma/2-\gamma^2/4-w+w^2$。均匀变量 $w$ 的均值、三阶矩均为零，二阶矩为 $\gamma^2/12$。展开得到
$$
\mathbb E_u s=1,\quad \mathbb E_u(s^2+2ab)=1+\gamma,\quad
\mathbb E_u s^3=1+\gamma^2,\quad \mathbb E_u(ab s)=\gamma/2 .
$$
代回各阶局部矩并积分即得 (63.1)。证毕。

## 63.2　有限参数没有确定的谱上端，而大参数恢复 MP

**定理 63.2（谱支撑与大参数极限）。** 对每个有限 $\alpha>0$，$\nu_{\alpha,\gamma}$ 的支撑无上界；当 $\alpha\to\infty$ 时，$\nu_{\alpha,\gamma}$ 弱收敛到第五章的 Marchenko–Pastur 分布 $\mu_\gamma$，且所有各阶矩收敛。

**证明。** 所有 Laguerre 路径权非负。仅保留一直停留在原点的路径，即得 $h_k\ge\gamma^{-1}\int_0^\gamma\mathbb E A_0^k\,du$。在 $0\le u\le\gamma/2$，$s=1+\gamma-2u\ge1$，所以 $A_0$ 的 Gamma 形状 $\alpha s\ge\alpha$。它的 $k$ 阶矩为 $\alpha^{-k}\prod_{r=0}^{k-1}(\alpha s+r)$，因此
$$
h_k\ge\tfrac12 \alpha^{-k}\prod_{r=0}^{k-1}(\alpha+r).
$$
对 $k$ 足够大，乘积至少有一半因子不小于 $k/2$；前半也都不小于 $\min(1,\alpha)>0$。故 $h_k^{1/k}\to\infty$。若支撑包含于 $[0,L]$ 的有限区间，这些根值至多为 $L$，矛盾。

对第二条结论，在 (62.2) 的每条固定路径里将停留权展开，合并所有共享原始变量的幂。$X,Y$ 的整数次矩分别为 $\prod_{r=0}^{k-1}(a+r/\alpha)$ 与 $\prod_{r=0}^{k-1}(b+r/\alpha)$，在位置区间上一致趋于 $a^k,b^k$。所以各固定路径的期望权趋于停留常值 $s$ 与边常值 $\sqrt{ab}$ 下的权。路径求和及位置积分给出 (55.1) 的矩，故趋到 $\mu_\gamma$ 的各阶矩。沿任意 $\alpha_j\to\infty$，第一矩控制紧性、更高阶矩控制截断尾部，因此任何子序列弱极限具有 MP 的全部矩。MP 具有有限支撑，偶矩可推出任何其他同矩测度也支撑在同一个紧集内（如定理 61.2）；多项式逼近则给唯一性。于是弱收敛也成立。证毕。

## 63.3　小参数端的分数矩控制

**引理 63.3（正半定阵的分数次迹）。** 对任意 $p\times p$ 半正定阵 $S$ 和 $0<r<1$，
$$
\operatorname{Tr}S^r\le\sum_{i=1}^p S_{ii}^r .
\tag{63.2}
$$

**证明。** 作正交或酉谱分解，写 $S_{ii}=\sum_j\lambda_j |U_{ij}|^2$，每行的权非负且和为一。由 $t^r$ 在 $[0,\infty)$ 上凹，$\sum_j \lambda_j^r|U_{ij}|^2\le (S_{ii})^r$。对 $i$ 求和并用每列权和为一得到 (63.2)。证毕。

**定理 63.4（小参数端的弱退化）。** 固定 $\gamma\in(0,1]$。对每个 $r\in(0,1)$，存在只依赖于 $r$ 的常数 $C_r$，使充分小的 $\alpha>0$ 满足
$$
\int x^r\,d\nu_{\alpha,\gamma}(x)\le C_r\alpha^{1-r}.
\tag{63.3}
$$
因此当 $\alpha\downarrow0$ 时，$\nu_{\alpha,\gamma}\Rightarrow\delta_0$，但这族测度的一阶矩恒为一。

**证明。** 先回到固定 $\alpha$ 下形成上章极限的有限矩阵。记 $\alpha_m=m\beta_m/2$。$S_m$ 的第 $j$ 个对角元为 $x_j^2+y_{j-1}^2$（首项没有第二个变量），所以它的分布为形状 $t_{j,m}\in(0,2\alpha_m]$、尺度 $1/\alpha_m$ 的 Gamma，因为 $p_m\le m$。对 $0<r<1$，其 $r$ 次矩为
$$
\alpha_m^{-r}\frac{\Gamma(t_{j,m}+r)}{\Gamma(t_{j,m})}
=\alpha_m^{-r} t_{j,m}\frac{\Gamma(t_{j,m}+r)}{\Gamma(t_{j,m}+1)}.
$$
当 $\alpha$ 足够小且 $m$ 充分大，$0<t_{j,m}\le1$，最后一个 Gamma 比在整个 $[0,1]$（连续延拓到零）上有统一上界。因此对各 $j$ 的期望至多 $C_r\alpha_m^{1-r}$。用 (63.2) 并除以 $p_m$ 得同样的期望谱积分上界。在固定 $\alpha$ 的 $m\to\infty$ 极限中，先取有界连续检验函数 $\min(x^r,M)$（$x\ge0$），由定理 62.2 与有界收敛，其期望谱积分趋于 $\int \min(x^r,M)\,d\nu_{\alpha,\gamma}$，且至多 $C_r\alpha^{1-r}$。令 $M\to\infty$，单调收敛给 (63.3)。

对每个 $\epsilon>0$，有 $\nu_{\alpha,\gamma}([\epsilon,\infty))\le C_r\epsilon^{-r}\alpha^{1-r}\to0$。非负支撑上的质量因此集中到零，由有界连续函数在零处的连续性即得弱收敛。但命题 63.1 给一阶矩恒为一，这个矩不随弱极限连续变化。证毕。

这里没有矛盾：弱收敛只能直接控制有界连续的检验函数，原始特征值 $x$ 并不有界。对于极小高温参数，极少量的远处谱点承担了不消失的一阶矩。它也说明不能只根据平均特征值判定大多数特征值的典型位置。

## 习题

[查看本章题解](SOLUTIONS.md#第六十三章)

<div data-mb-exercise="ch63-ex01">

不用局部三阶矩的完整推导，直接计算 $\mathbb E_u(ab s)$ 与 $\mathbb E_u s^3$，其中 $u$ 在 $[0,\gamma]$ 上均匀，验证命题 63.1 的三阶矩在大参数端的首项。

</div>

<div data-mb-exercise="ch63-ex02">

令 $\gamma=1/2,\alpha=2$，计算 $\nu_{\alpha,\gamma}$ 的前三阶矩，并比较与 $\mu_{1/2}$ 的同三阶矩。指出哪两个矩能够区分它们。

</div>

<div data-mb-exercise="ch63-ex03">

固定 $R>0$，利用定理 63.4 证明 $\int (x-R)_+\,d\nu_{\alpha,\gamma}(x)\to1$（$\alpha\downarrow0$）。解释它和在任意固定正阈值以上的质量趋零为什么可以同时成立。

</div>

<div data-mb-exercise="ch63-ex04">

对 $S=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 核对 (63.2) 在 $r=1/2$ 时为严格不等式；再从 (63.3) 推出固定 $\epsilon>0$ 时，极小参数下位于 $\epsilon$ 以上的谱质量的上界数量级。

</div>

<div data-mb-exercise="ch63-ex05">

说明对固定有限正参数的 $\nu_{\alpha,\gamma}$，不能将 $(1+\sqrt\gamma)^2$ 当成逐谱的硬上界；但为什么参数趋于无穷时仍可以将其作为弱极限测度的支撑上端？请区别定理 63.2 的两个结论。

</div>
