# 第一百四十九章　Heisenberg CR 模型与 Fourier–Fock 约化

上一章的接触分布与 Levi 括号可以在一个简单的严格拟凸非紧边界上完整算出来。这个模型不仅展示复切向量场为何不交换，还允许沿横向坐标作 Fourier 变换，将 CR 方程化成普通全纯函数和 Gaussian 权重的问题。这样可以把边界分析与前面 Bargmann–Fock 空间的再生核联系起来。

## 149.1　模型边界上的复切场与接触形式

取 $\mathbb C^{m+1}$ 中的域 $\operatorname{Im}w>|z|^2$，$z\in\mathbb C^m$、$m\ge1$，其边界为 $M=\{\operatorname{Im}w=|z|^2\}$，取 $r=|z|^2-\operatorname{Im}w$ 为定义函数。用 $(z,t)\in\mathbb C^m\times\mathbb R$ 参数化 $M$，其中 $w=t+i|z|^2$。环境中切向 $(1,0)$ 向量 $\partial_{z_j}+2i\bar z_j\partial_w$ 满足 $\partial r(L)=0$；它在边界坐标中对应
$$
                     L_j=\partial_{z_j}+i\bar z_j\partial_t,\qquad
                     \bar L_j=\partial_{\bar z_j}-iz_j\partial_t.
\tag{149.1}
$$
例如 $L_j(w)=2i\bar z_j$ 而 $L_j(\bar w)=0$，直接符合环境方向。由 (148.2)，在 $M$ 上的接触形式为
$$
                 \theta=\tfrac12 dt+\tfrac i2
                                     \sum_j(z_jd\bar z_j-\bar z_jdz_j).
\tag{149.2}
$$
求导得 $d\theta=i\sum_jdz_j\wedge d\bar z_j$。所以 $\theta(L_j)=0$，Levi 矩阵在这些框架中为 $I_m$，严格正。按 (149.1) 直接求 Lie 括号：
$$
                   [L_j,L_k]=0,\quad
                   [\bar L_j,\bar L_k]=0,\quad
                   [L_j,\bar L_k]=-2i\delta_{jk}\partial_t.
\tag{149.3}
$$
混合括号产生原复切方向之外的实横向场，与上一章的 Levi 括号公式一致，因为 $\theta([L_j,\bar L_k])=-i\delta_{jk}$。Reeb 场为 $2\partial_t$，显然满足 $\theta(2\partial_t)=1,\ d\theta(\partial_t,\cdot)=0$。

## 149.2　实水平向量场与 Heisenberg 群

写 $z_j=x_j+iy_j$，定义实水平场
$$
          X_j=L_j+\bar L_j=\partial_{x_j}+2y_j\partial_t,\qquad
          Y_j=i(L_j-\bar L_j)=\partial_{y_j}-2x_j\partial_t .
$$
它们满足 $[X_j,Y_k]=-4\delta_{jk}\partial_t$，其它同类括号均为零。实场 $\partial_t$ 与这些向量场均交换。故 $H$ 加上由其一重括号产生的方向已经张成整个切丛，这是典型的二步括号生成结构。

这一结构也可写为显式群乘法。令
$$
        (z,t)\cdot(w,s)=(z+w,\ t+s+2\operatorname{Im}(z\cdot\bar w)).
\tag{149.4}
$$
其中点乘表示 $\sum_j z_j\bar w_j$；结合律由实双线性函数 $2\operatorname{Im}(z\cdot\bar w)$ 的两次展开得到。例如第三分量在两个结合次序下都为 $t+s+q+2\operatorname{Im}(z\cdot\bar w+z\cdot\bar v+w\cdot\bar v)$。单位元为 $(0,0)$，逆为 $(-z,-t)$。在单位元处取 $x_j,y_j$ 方向，沿左乘 $(z,t)$ 的微分分别得 $\partial_{x_j}+2y_j\partial_t$ 和 $\partial_{y_j}-2x_j\partial_t$，正是上式的实水平场。这个实 Lie 群叫 Heisenberg 群；中心方向就是由水平场括号产生的 $t$ 方向。本章仅用这一显式模型，不假设任意严格拟凸边界都与它局部 CR 等价。

## 149.3　CR 方程的单频率约化

一个光滑边界函数 $f$ 称为 CR 函数，若 $\bar L_j f=0$ 对所有 $j$ 成立。环境全纯函数限制到 $M$ 自动满足这一条件，因为 $\bar L_j$ 为环境 $(0,1)$ 切方向。考虑边界的单频率形式
$$
                              f(z,t)=e^{i\lambda t}g(z),
                                      \qquad\lambda\in\mathbb R.
$$
代入 (149.1)，CR 方程等价于
$$
                        (\partial_{\bar z_j}+\lambda z_j)g=0
                                            \quad(1\le j\le m).
\tag{149.5}
$$
由于 $\partial_{\bar z_j}e^{\lambda|z|^2}=\lambda z_j e^{\lambda|z|^2}$，其全部光滑解为
$$
                             g(z)=e^{-\lambda|z|^2}h(z)
\tag{149.6}
$$
其中 $h$ 为整函数（该条件来自 $e^{\lambda|z|^2}g$ 的所有反全纯偏导为零）。事实上在 $\lambda>0$ 时，环境全纯函数 $e^{i\lambda w}h(z)$ 限制到 $w=t+i|z|^2$ 正好给 (149.6) 的边界函数。这里对每个单频率的延拓是显式的，不需要一般 CR 延拓定理。

若要求 $g\in L^2(\mathbb C^m,dV)$，等价于
$$
                         \int_{\mathbb C^m}|h(z)|^2
                                        e^{-2\lambda|z|^2}\,dV(z)<\infty.
\tag{149.7}
$$
当 $\lambda\le0$，权重至少为 $1$，故 $h$ 若满足此条件则是整个复空间上的平方可积整函数，必须恒零：固定任一点的任意半径球，用 $|h|^2$ 的次调和平均不等式估计该点值，右端至多为全空间 $L^2$ 范数平方除以球体积，让半径趋于无穷即为零。当 $\lambda>0$，(149.7) 正是 Gaussian Fock 空间。这样，严格拟凸模型的 CR 方程在横向 Fourier 变量上选择了正频率。

## 149.4　Fock 模式投影及带衰减的核

固定 $\lambda>0$，第 25 章的 Gaussian Fock 核（参数取 $2\lambda$）给 (149.7) 中整函数的正交投影核
$$
                        K_\lambda(z,w)=
                             (2\lambda/\pi)^m\exp(2\lambda z\cdot\bar w).
$$
其公式也可从单项式正交基重算：在权 $e^{-2\lambda|z|^2}dV$ 中，$z^\alpha$ 的范数平方为 $\pi^m\alpha!/(2\lambda)^{m+|\alpha|}$，倒数加权求和即上式。通过酉映射 $h\mapsto e^{-\lambda|z|^2}h$ 回到无权 $g$ 空间，投影到满足 (149.5) 的平方可积解的核为
$$
           P_\lambda(z,w)=(2\lambda/\pi)^m
                     \exp(-\lambda(|z|^2+|w|^2)+2\lambda z\cdot\bar w).
\tag{149.8}
$$

若对一般函数采用 $t$ 的 Fourier 变换 $\widehat f(z,\lambda)=\int_{\mathbb R}e^{-i\lambda t}f(z,t)\,dt$，其逆带系数 $1/(2\pi)$，则 (149.1) 中的 $t$ 导数乘 $i\lambda$，给 (149.5) 的族。对 Schwartz 函数可直接交换微分积分；若考虑 $L^2$ 的弱 CR 方程，可用分布 Fourier 变换、Fubini 与可数稠密测试函数族，把方程解释为几乎处处 $\lambda$ 的分布方程 (149.5)，并用局部 Weyl 型引理（分布全纯意味着有全纯代表）得到同一 (149.6) 的解空间。这是常用外部正则性输入。在 Plancherel 同构下，$L^2$ CR 子空间的投影由 $\lambda>0$ 逐纤维投影 $P_\lambda$ 给出，其它频率投影为零。

为使逆 Fourier 积分在任意两边界点处绝对收敛，先将正频率核额外乘 $e^{-\epsilon\lambda}$（$\epsilon>0$），得到平滑参数下的核
$$
\begin{aligned}
 S_\epsilon((z,t),(w,s))
   &=\frac1{2\pi}\int_0^\infty e^{i\lambda(t-s)-\epsilon\lambda}
                                                P_\lambda(z,w)\,d\lambda\\
   &=\frac{2^{m-1}m!}{\pi^{m+1}}\,
        \left(\epsilon+|z-w|^2-i(t-s+2\operatorname{Im}(z\cdot\bar w))\right)^{-m-1}.
\end{aligned}
\tag{149.9}
$$
因为括号中的复数 $A$ 实部为 $\epsilon+|z-w|^2>0$，所以可通过反复积分分部或从 $\int_0^\infty e^{-A\lambda}d\lambda=A^{-1}$ 求导得 $\int_0^\infty\lambda^m e^{-A\lambda}d\lambda=m!/A^{m+1}$，进而得到 (149.9)。对 $L^2$ 函数，相应带衰减的投影算子强收敛到 CR 投影（在 Fourier 变换中逐频率乘 $e^{-\epsilon\lambda}$，由支配收敛及各投影范数至多为 $1$）。而 $\epsilon=0$ 的点态核在对角附近有奇性，不应无条件当作普通绝对可积核；严格的边界核需取上述算子或分布极限。

## 习题

<div data-mb-exercise="ch149-ex01">

**练习 149.1。** 从边界参数 $w=t+i|z|^2$ 直接验证 (149.1)，检查 $L_j$ 对 $w,\bar w$ 的导数，并计算 $[L_j,\bar L_k]$。

</div>

<div data-mb-exercise="ch149-ex02">

**练习 149.2。** 对 $m=1$，从 (149.4) 的左平移微分得到 $X,Y$，验证 $[X,Y]=-4\partial_t$，并用 (149.2) 核对 $\theta(X)=\theta(Y)=0$。

</div>

<div data-mb-exercise="ch149-ex03">

**练习 149.3。** 固定 $\lambda>0$，设 $m=1$、$h(z)=z^k$（$k\ge0$），计算 $g(z)=e^{-\lambda|z|^2}z^k$ 的无权 $L^2$ 范数平方。由此重建 (149.8) 的 $m=1$ 形式。

</div>

<div data-mb-exercise="ch149-ex04">

**练习 149.4。** 证明若 $\lambda<0$，满足 (149.5) 的光滑平方可积函数只能为零。与 $\lambda>0$ 的情形比较。

</div>

<div data-mb-exercise="ch149-ex05">

**练习 149.5。** 对 $m=1$ 的 (149.9)，计算 $z=w=0$ 时的衰减核，并解释为什么当 $\epsilon\downarrow0$ 且 $t=s$ 时不能将极限视为有限的点态值。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十九章)
