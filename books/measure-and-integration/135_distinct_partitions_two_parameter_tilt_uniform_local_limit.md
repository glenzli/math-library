# 第一百三十五章　互异正整数分拆的双参数 Gibbs 分布与一致二维局部极限定理

第133–134章研究单一温度参数下的条件高斯极限。本章引入控制部件数的参数（化学势），建立双参数 Gibbs 分布。通过在化学势的固定紧区间内一致控制特征函数，证明参数一致的二维局部极限定理，为内部鞍点处的精确计数渐近提供依据。

## 135.1 双参数 Gibbs 分布与计数恒等式

取 $t>0,b\in\mathbb R$。定义

$$
Z(t,b)=\prod_{j\ge1}(1+e^{b-tj}),\qquad
p_{tj,b}=\frac1{1+e^{tj-b}}.
$$

令 $\xi_j$ 相互独立、成功概率为 $p_{tj,b}$，记 $K=\sum_j\xi_j$、$X=\sum_j j\xi_j$。因 $\sum_j p_{tj,b}<\infty$，两个随机和几乎必然有限。对任意有限正整数部件集合 $S$，

$$
\mathbb P_{t,b}(\{j:\xi_j=1\}=S)
=Z(t,b)^{-1}\exp\left(b|S|-t\sum_{j\in S}j\right).
$$

若 $Q(n,k)$ 表示整数 $n$ 的互异正整数分拆中恰有 $k$ 个部件的数，则

$$
\boxed{\mathbb P_{t,b}(K=k,X=n)=Z(t,b)^{-1}e^{bk-tn}Q(n,k).}
$$

其中 $n,k$ 为非负整数，不可行的组合计数定义为零；条件律只在该计数为正时定义。同一对 $(n,k)$ 的所有集合概率相同。因此可以联合调节 $t$ 及 $b$ 以调整能量中心和部件占据概率。

## 135.2 参数积分、矩及其一致渐近

定义

$$
p_b(x)=\frac1{1+e^{x-b}},\quad q_b(x)=p_b(x)(1-p_b(x))=-\partial_xp_b(x),
$$

$$
C(b)=\int_0^\infty\log(1+e^{b-x})dx,\quad
L(b)=\log(1+e^b),\quad A(b)=\frac1{1+e^{-b}}.
$$

这些函数严格正且光滑。对 $b$ 在任意紧区间上，所有相关被积函数及有限阶导数在 $x\to\infty$ 具有一致的指数衰减上界，故允许在积分号内对参数求导。利用 $\partial_b\log(1+e^{b-x})=p_b(x)$ 和原函数计算，

$$
C'(b)=\int_0^\infty p_b(x)dx=L(b),\qquad C''(b)=L'(b)=A(b).
$$

再由分部积分得

$$
\int_0^\infty xp_b(x)dx=C(b),\quad
\int_0^\infty q_b(x)dx=A(b),\quad
\int_0^\infty xq_b(x)dx=L(b),\quad
\int_0^\infty x^2q_b(x)dx=2C(b).
$$

第132章的二阶梯形求积公式对本章相关函数（包括 $x,x^2$ 因子）具有统一误差常数，只要 $b$ 限制在紧区间：因为这些函数及其二阶 $x$ 导数在紧 $x$ 区间一致有界，在尾部由统一指数包络支配。各函数在零点的值为 $L(b),A(b),q_b(0)=A(b)(1-A(b))$，含正整数幂 $x$ 因子的为零。设 $k_{t,b}=\mathbb E K$，$m_{t,b}=\mathbb E X$，得到下列展开

$$
\begin{aligned}
\log Z(t,b)&=C(b)t^{-1}-L(b)/2+O(t),\\
k_{t,b}&=L(b)t^{-1}-A(b)/2+O(t),\\
m_{t,b}&=C(b)t^{-2}+O(1),\\
\operatorname{Var}K&=A(b)t^{-1}-q_b(0)/2+O(t),\\
\operatorname{Cov}(K,X)&=L(b)t^{-2}+O(1),\\
\operatorname{Var}X&=2C(b)t^{-3}+O(t^{-1}).
\end{aligned}
$$

上述各 $O$ 常数都可取与紧区间内的 $b$ 无关。考虑归一化的中心向量

$$
Y_{t,b}=(t^{1/2}(K-k_{t,b}),\ t^{3/2}(X-m_{t,b}))
$$

的协方差矩阵一致趋向

$$
\Sigma_b=\begin{pmatrix}A(b)&L(b)\\L(b)&2C(b)\end{pmatrix}.
$$

它对每个实 $b$ 严格正定，因为

$$
(u,v)\Sigma_b(u,v)^\mathsf T
=\int_0^\infty(u+vx)^2q_b(x)dx>0
\quad ((u,v)\ne(0,0)).
$$

故 $\Delta(b)=2A(b)C(b)-L(b)^2>0$，在任意紧 $b$ 区间内最小特征值及行列式具有统一的正常数下界，这由矩阵的连续性及紧性得出。

## 135.3 联合特征函数中心展开的参数一致性

设中心化特征函数为 $\Psi_{t,b}(u,v)=\mathbb E e^{i(uY_{t,b,1}+vY_{t,b,2})}$。固定 $(u,v)$，逐项令
$W_{tj,b}=t^{1/2}(u+vtj)(\xi_j-p_{tj,b})$。如第133章，

$$
\sum_j\mathbb E|W_{tj,b}|^3
\le t^{3/2}\sum_j|u+vtj|^3q_b(tj)=O(t^{1/2}).
$$

对紧区间中的 $b$，可用 $q_b(x)\le e^{b-x}\le C_I e^{-x}$，故三阶矩和的估计关于参数一致；单项方差一致为 $O(t)$，方差总和统一有界并由第2节趋向 $(u,v)\Sigma_b(u,v)^\mathsf T$。令 $z_{tj,b}=\mathbb E e^{iW_{tj,b}}-1$，Taylor 余项给

$$
z_{tj,b}=-\tfrac12\mathbb E W_{tj,b}^2+R_{tj,b},\qquad
\sup_b\sum_j|R_{tj,b}|=O(t^{1/2}).
$$

因此 $\sup_{j,b}|z_{tj,b}|\to0$ 且 $\sup_b\sum_j|z_{tj,b}|$ 有界，进而 $\sup_b\sum_j|z_{tj,b}|^2\to0$。取以1为中心的固定解析对数分支，逐项使用 $\log(1+z)=z+O(|z|^2)$，如第133章由独立性和中心化确定性级数的绝对收敛性，传递至无穷乘积，得

$$
\boxed{\sup_{b\in I}
|\Psi_{t,b}(u,v)-e^{-(u,v)\Sigma_b(u,v)^\mathsf T/2}|\to0}
$$

对每个固定 $(u,v)$、任意固定紧区间 $I\subset\mathbb R$ 成立。这是参数一致的点态特征函数近似。

## 135.4 基本频域衰减估计的参数一致性

未中心化的两个整数变量特征函数为

$$
\Phi_{t,b}(\theta,\varphi)
=\prod_{j\ge1}(1-p_{tj,b}+p_{tj,b}e^{i(\theta+j\varphi)}).
$$

按第134章单因子模平方估计，

$$
|\Phi_{t,b}|\le
\exp\left(-2\sum_j q_b(tj)\sin^2((\theta+j\varphi)/2)\right).
$$

置 $L_t=\lfloor1/t\rfloor$。对 $j\le L_t$、$b\in I$，$tj\in[0,1]$，且 $q_b(tj)$ 在这一紧集上严格正，具有统一正下界。第134章的三角和引理不依赖 $b$，在 $|\theta|,|\varphi|\le\pi$ 上给

$$
\sum_{j=1}^{L_t}\sin^2((\theta+j\varphi)/2)\ge
\begin{cases}
c(L_t\theta^2+L_t^3\varphi^2),&|\varphi|\le1/L_t,\\
cL_t,&1/L_t<|\varphi|\le\pi.
\end{cases}
$$

具体地，当频率 $\varphi$ 位于低频区间时，使用 $|\theta+j\varphi|\le\pi+1$ 上的平方下界，中心化平方和包含 $L_t(L_t^2-1)\varphi^2/12$；中频情形取前 $\lfloor1/|\varphi|\rfloor$ 项得到 $\gtrsim|\varphi|^{-1}\gtrsim L_t$，高频情形用有限等比和公式控制余弦和。故整个基本频域的特征函数模长界也关于 $b\in I$ 一致成立，只需令正常数依赖该紧区间：

$$
|\Phi_{t,b}(\theta,\varphi)|\le
\begin{cases}
e^{-c_I(L_t\theta^2+L_t^3\varphi^2)},&|\varphi|\le1/L_t,\\
e^{-c_I L_t},&|\varphi|>1/L_t .
\end{cases}
$$

该全频域估计直接应用第134章的二维三角和引理。

## 135.5 参数一致的二维局部极限定理

记 $g_b(x,y)$ 为协方差 $\Sigma_b$ 的中心二维高斯密度：

$$
g_b(x,y)=\frac1{2\pi\sqrt{\Delta(b)}}
\exp[-\tfrac12(x,y)\Sigma_b^{-1}(x,y)^\mathsf T].
$$

则对任意紧区间 $I$，

$$
\boxed{\sup_{b\in I,\ k,n\in\mathbb Z}
\left|t^{-2}\mathbb P_{t,b}(K=k,X=n)
-g_b(t^{1/2}(k-k_{t,b}),t^{3/2}(n-m_{t,b}))\right|\to0.}
$$

沿用第134章 Fourier 反演证明，并验证关于参数的一致性。将 $\theta=t^{1/2}u,\varphi=t^{3/2}v$，中心化特征函数在缩放矩形外零延拓为 $\widetilde\Psi_{t,b}$。矩形面积为 $4\pi^2t^{-2}$。在 $\varphi$ 的低频区间，模长由第4节统一控制为 $e^{-c'_I(u^2+v^2)}$，因为 $L_t t$ 与 $L_t^3t^3$ 均趋一。该区域最终包含每个固定点；目标高斯特征函数亦统一受正定性给出的可积高斯包络控制。由第135.3节的参数一致点态极限，将绝对差关于 $b\in I$ 取上确界后积分，由支配收敛定理，得到低频区域的 $L^1$ 误差统一趋零。此处关于 $b$ 的函数连续：固定 $t>0$ 时，乘积因子与中心均值的级数在紧参数区间内均由相应指数尾部的可求和序列一致控制，紧区间上的上确界可通过可数稠密子集计算，所以被积上确界可测。剩余矩形的积分统一至多 $4\pi^2t^{-2}e^{-c_I L_t}\to0$。于是

$$
\sup_{b\in I}\int_{\mathbb R^2}
\left|\widetilde\Psi_{t,b}(u,v)-e^{-(u,v)\Sigma_b(u,v)^\mathsf T/2}\right|dudv\to0 .
$$

整数反演的 Jacobi 行列式为 $t^2$，高斯反演具有相同 Fourier 归一化，二者相减的误差统一不超过 $(2\pi)^{-2}$ 乘该 $L^1$ 误差，与 $k,n$ 无关。因此允许参数 $b$ 随所指定的部件数改变，但只在紧参数区间内；若 $b\to\pm\infty$，须重新验证协方差及高频估计是否具有所需的一致性。

## 135.6 习题

<div data-mb-exercise="ch135-ex01">

证明双参数成功集合概率和精确计数恒等式，并说明固定整数能量与部件数条件下的均匀性。

</div>

<div data-mb-exercise="ch135-ex02">

计算 $C,L,A$ 的导数与 $p_b,q_b$ 的相关矩积分，证明期望、协方差及热迹的统一梯形渐近和矩阵严格正定性。

</div>

<div data-mb-exercise="ch135-ex03">

证明在任意固定紧 $b$ 区间上缩放联合特征函数的中心展开一致有效。

</div>

<div data-mb-exercise="ch135-ex04">

解释上一章全基本域三角和界为何给本章沿参数紧集一致的特征函数模长衰减。

</div>

<div data-mb-exercise="ch135-ex05">

证明双参数一致二维局部极限定理，特别是缩放后 Fourier 积分的参数一致 $L^1$ 收敛及整数点的一致误差。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十五章)
