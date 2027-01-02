# 第一百三十五章　互异正整数分拆的双参数 Gibbs 分布与一致二维局部极限定理

第133–134章固定温度参数并针对典型部件数求得条件 Gaussian 极限。如果希望计算远离典型中心但仍可行的指定部件数，则需要另一个化学势参数，将原先的稀有部件数倾斜至新分布的中心。本章引入部件权，并证明对该参数的紧集一致局部极限，为下一章的精确双参数鞍点计算准备。

## 135.1 两参数 Gibbs 分布

取 $t>0,b\in\mathbb R$。定义

$$
Z(t,b)=\prod_{j\ge1}(1+e^{b-tj}),\qquad
p_{tj,b}=\frac1{1+e^{tj-b}}.
$$

令 $\xi_j$ 相互独立、成功概率为 $p_{tj,b}$，记 $K=\sum_j\xi_j$、$X=\sum_j j\xi_j$。因 $\sum_j p_{tj,b}<\infty$，两随机和几乎必然有限。对任意有限部件集合 $S$，

$$
\mathbb P_{t,b}(\{j:\xi_j=1\}=S)
=Z(t,b)^{-1}\exp\left(b|S|-t\sum_{j\in S}j\right).
$$

若 $Q(n,k)$ 表示整数 $n$ 的不同正部件分拆中恰有 $k$ 个部件的数，则

$$
\boxed{\mathbb P_{t,b}(K=k,X=n)=Z(t,b)^{-1}e^{bk-tn}Q(n,k).}
$$

其中 $n\ge0,k\ge0$，不可能的组合取零。同一对 $(n,k)$ 的所有集合概率相同。现在可以同时用 $t$ 改变能量中心、用 $b$ 改变部件占据程度。

## 135.2 参数积分及统一渐近

定义

$$
p_b(x)=\frac1{1+e^{x-b}},\quad q_b(x)=p_b(x)(1-p_b(x))=-\partial_xp_b(x),
$$

$$
C(b)=\int_0^\infty\log(1+e^{b-x})dx,\quad
L(b)=\log(1+e^b),\quad A(b)=\frac1{1+e^{-b}}.
$$

这些函数严格正且光滑。对 $b$ 在任意紧区间上，所有相关被积函数及有限阶导数在 $x\to\infty$ 有一致指数衰减支配，所以允许在参数积分中求导。利用 $\partial_b\log(1+e^{b-x})=p_b(x)$ 和原函数计算，

$$
C'(b)=\int_0^\infty p_b(x)dx=L(b),\qquad C''(b)=L'(b)=A(b).
$$

分部积分还给

$$
\int_0^\infty xp_b(x)dx=C(b),\quad
\int_0^\infty q_b(x)dx=A(b),\quad
\int_0^\infty xq_b(x)dx=L(b),\quad
\int_0^\infty x^2q_b(x)dx=2C(b).
$$

第132章的二阶梯形公式对本章相关函数（包括 $x,x^2$ 因子）具有统一误差常数，只要 $b$ 限制在紧区间：因为这些函数及其二阶 $x$ 导数在紧 $x$ 区间一致有界，在尾部由统一指数包络支配。各函数在零点的值为 $L(b),A(b),q_b(0)=A(b)(1-A(b))$，带正次 $x$ 因子的为零。设 $k_{t,b}=\mathbb E K$，$m_{t,b}=\mathbb E X$，分别推出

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

这些 $O$ 常数都可取与紧区间内的 $b$ 无关。缩放中心化向量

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

故 $\Delta(b)=2A(b)C(b)-L(b)^2>0$，在任意紧 $b$ 区间内最小特征值及行列式都有统一正常数下界，由矩阵连续性及紧性直接得出。

## 135.3 联合特征函数中心展开的一致性

设中心化特征函数为 $\Psi_{t,b}(u,v)=\mathbb E e^{i(uY_{t,b,1}+vY_{t,b,2})}$。固定 $(u,v)$，逐项令
$W_{tj,b}=t^{1/2}(u+vtj)(\xi_j-p_{tj,b})$。如第133章，

$$
\sum_j\mathbb E|W_{tj,b}|^3
\le t^{3/2}\sum_j|u+vtj|^3q_b(tj)=O(t^{1/2}).
$$

对紧区间中的 $b$，可用 $q_b(x)\le e^{b-x}\le C e^{-x}$，故最右界统一；单项方差统一为 $O(t)$，方差总和统一有界并由第2节趋向 $(u,v)\Sigma_b(u,v)^\mathsf T$。令 $z_{tj,b}=\mathbb E e^{iW_{tj,b}}-1$，Taylor 余项给

$$
z_{tj,b}=-\tfrac12\mathbb E W_{tj,b}^2+R_{tj,b},\qquad
\sup_b\sum_j|R_{tj,b}|=O(t^{1/2}).
$$

因此 $\sup_{j,b}|z_{tj,b}|\to0$ 且 $\sup_b\sum_j|z_{tj,b}|$ 有界，进而 $\sup_b\sum_j|z_{tj,b}|^2\to0$。在一个固定的一附近对数分支内逐项使用 $\log(1+z)=z+O(|z|^2)$，如第133章由独立性和绝对收敛的确定性中心化和传递至无限乘积，得

$$
\boxed{\sup_{b\in I}
|\Psi_{t,b}(u,v)-e^{-(u,v)\Sigma_b(u,v)^\mathsf T/2}|\to0}
$$

对每个固定 $(u,v)$、任意固定紧区间 $I\subset\mathbb R$ 成立。这是参数一致的点态特征函数近似，而不只是每个固定参数分别收敛。

## 135.4 全基本域模长界的统一性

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

置 $L_t=\lfloor1/t\rfloor$。对 $j\le L_t$、$b\in I$，$tj\in[0,1]$，且 $q_b(tj)$ 在此两个变量的紧集上严格正，具有统一正下界。第134章的三角和引理完全不涉及 $b$，在 $|\theta|,|\varphi|\le\pi$ 上给

$$
\sum_{j=1}^{L_t}\sin^2((\theta+j\varphi)/2)\ge
\begin{cases}
c(L_t\theta^2+L_t^3\varphi^2),&|\varphi|\le1/L_t,\\
cL_t,&1/L_t<|\varphi|\le\pi.
\end{cases}
$$

回顾其关键步骤：小 $\varphi$ 用 $|\theta+j\varphi|\le\pi+1$ 上的平方下界，中心化二次和含 $L_t(L_t^2-1)\varphi^2/12$；中频取前 $\lfloor1/|\varphi|\rfloor$ 项得到 $\gtrsim|\varphi|^{-1}\gtrsim L_t$，高频由有限等比和统一控制余弦和。故本章的完整特征函数收缩也统一于 $b\in I$，只需将正系数按紧区间稍作调整：

$$
|\Phi_{t,b}(\theta,\varphi)|\le
\begin{cases}
e^{-c_I(L_t\theta^2+L_t^3\varphi^2)},&|\varphi|\le1/L_t,\\
e^{-c_I L_t},&|\varphi|>1/L_t .
\end{cases}
$$

这里使用上一章已经完整证明的二元三角和引理，而不是假定中心展开足以估计全频率。

## 135.5 参数一致的二维局部极限定理

记 $g_b(x,y)$ 为协方差 $\Sigma_b$ 的中心二维 Gaussian 密度：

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

证明沿用第134章 Fourier 反演，但必须核实每步一致性。将 $\theta=t^{1/2}u,\varphi=t^{3/2}v$，中心化特征函数在缩放矩形外零延拓为 $\widetilde\Psi_{t,b}$。矩形面积为 $4\pi^2t^{-2}$。在小 $\varphi$ 区域，模长由第4节统一控制为 $e^{-c'_I(u^2+v^2)}$，因为 $L_t t$ 与 $L_t^3t^3$ 均趋一。该区域最终包含每个固定点；目标 Gaussian 特征函数亦统一受正定性给出的可积 Gaussian 包络控制。由第3节点态的参数一致性，将绝对差对 $b\in I$ 取上确界再积分，用支配收敛，得到小频区域的 $L^1$ 误差统一趋零。这里关于 $b$ 的函数连续，紧区间上的上确界可通过可数稠密子集计算，所以被积上确界可测。剩余矩形的积分统一至多 $4\pi^2t^{-2}e^{-c_I L_t}\to0$。于是

$$
\sup_{b\in I}\int_{\mathbb R^2}
\left|\widetilde\Psi_{t,b}(u,v)-e^{-(u,v)\Sigma_b(u,v)^\mathsf T/2}\right|dudv\to0 .
$$

整数反演的 Jacobian 为 $t^2$，Gaussian 反演具有相同 Fourier 归一化，二者相减的误差统一不超过 $(2\pi)^{-2}$ 乘该 $L^1$ 误差，与 $k,n$ 无关。得到所需结论。这将允许 $b$ 随所指定的部件数改变，但只在紧参数区间内；若 $b\to\pm\infty$，必须重新控制退化的协方差及高频估计。

## 习题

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

证明双参数一致二维局部极限，特别是缩放后 Fourier 积分的参数一致 $L^1$ 收敛及整数点的一致误差。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十五章)
