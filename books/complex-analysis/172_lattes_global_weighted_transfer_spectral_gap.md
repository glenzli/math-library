# 第一百七十二章 Lattès 全实参数加权转移的正本征函数与耦合谱隙

第170章用有界算子局部摄动得到零参数附近的解析压力。为讨论全实参数，需要证明大指数权下也存在严格正本征函数，以及归一化后的 Markov 逆像核依旧有谱隙。本章借助 Lattès 平坦商度量下的显式计重逆像配对，先构造对数 Lipschitz 的正本征函数，再用成功配对事件建立谱隙；因此不必把零参数处的摄动结果直接推广至远处。

## 172.1 正函数锥和归一化映射

沿用 $X=\mathbb P^1$ 上的平坦商度量 $d_Q$，直径记 $D_Q>0$。令 $T=R_c$ 为第163章倍乘 Lattès 映射，逆像重数总和 $m=\deg T=|c|^2$，$\rho=|c|^{-1}<1$。$P$ 为计重均匀逆像平均，$\mu$ 为原平衡概率。固定实 Lipschitz 函数 $f$，系数 $L_f=\operatorname{Lip}(f)$。对任意固定实数 $t$，令

$$
\mathcal L_tg=P(e^{tf}g).
$$

最基本的结构是第167章的计重配对：对任意目标 $x,y$，可配对各自 $m$ 个逆像 $x_i,y_i$（包括重数）使 $d_Q(x_i,y_i)\le\rho d_Q(x,y)$。它不要求球面全局选取无分歧的独立逆支。

设 $K=|t| L_f\rho/(1-\rho)$。在实连续函数空间中考虑集合

$$
\mathcal C_K=\{h\ge0:\ \mu(h)=1,\
h(x)\le e^{K d_Q(x,y)}h(y)\text{ 对所有 }x,y\}.
$$

它非空（含常函数1）、凸、闭。对任意成员，积分比较不等式给 $e^{-KD_Q}\le h(x)\le e^{KD_Q}$，故实际严格正。而 $h(x)-h(y)\le h(y)(e^{Kd_Q(x,y)}-1)\le K e^{2KD_Q}d_Q(x,y)$（交换 $x,y$ 同理），故函数族一致有界、等度 Lipschitz。由 Arzelà–Ascoli 定理，$\mathcal C_K$ 在一致范数下紧；$K=0$ 时它就是单点1。

对配对逆像，由 $e^{tf(x_i)}h(x_i)\le e^{(|t|L_f+K)\rho d_Q(x,y)}e^{tf(y_i)}h(y_i)$，而 $(|t|L_f+K)\rho=K$，所以 $\mathcal L_t h$ 满足相同的比值约束。归一化映射

$$
\mathcal N(h)=\frac{\mathcal L_t h}{\mu(\mathcal L_t h)}
$$

的分母严格正，并在上述紧集上统一正下界；它连续且自映 $\mathcal C_K$。使用 Schauder 不动点定理（紧凸集合上的连续自映有不动点），得到 $h_t\in\mathcal C_K$、$\lambda_t=\mu(\mathcal L_t h_t)>0$ 满足

$$
\boxed{\mathcal L_t h_t=\lambda_t h_t,\quad\mu(h_t)=1,\quad
\operatorname{Lip}(\log h_t)\le K.}
$$

此结论对于任意实 $t$，而不只是小参数，均成立。Schauder 定理这里应用于紧凸函数集合，不是假设整个 Lipschitz 算子紧。

## 172.2 归一化转移与配对权重

定义归一化算子

$$
M_t g(x)=\frac{\mathcal L_t(h_tg)(x)}{\lambda_t h_t(x)}
=\sum_{i=1}^m w_i(x)g(x_i),\qquad
w_i(x)=\frac{e^{tf(x_i)}h_t(x_i)}{m\lambda_t h_t(x)} .
$$

$w_i(x)>0$、$\sum_iw_i(x)=1$，所以 $M_t$ 为 Markov 逆像转移算子，保持常数1、正性及连续性。计重索引即使代表同一点也仍作为独立的权重项配对。在第1节的配对下，

$$
|\log w_i(x)-\log w_i(y)|
\le [(|t|L_f+K)\rho+K]d_Q(x,y)=2K d_Q(x,y).
$$

因此两个索引权重列的总公共质量不少于 $e^{-2K d_Q(x,y)}$：每项 $\min(w_i(x),w_i(y))\ge e^{-2K d_Q(x,y)}w_i(x)$，求和即可。把公共质量放在配对索引 $(i,i)$，剩余质量作任意耦合（剩余总量相等，可用归一化乘积分布），得到正确的两个边缘核，且以至少上述指数概率匹配成功、成功时新点距离 $\le\rho d_Q(x,y)$。

对固定初始点对 $(x,y)$ 和任意有限步数 $n$，递归应用这一耦合构造有限树上的两个路径概率。仅需有限层有限树中作配对选择，故无需先证明全空间存在光滑或联合可测的逆支选择。设 $A_n$ 为每一步均匹配成功的事件，记 $d=d_Q(x,y)$。给定前面都成功时第 $j$ 步前的距离不超过 $\rho^j d$，条件成功概率至少 $e^{-2K\rho^j d}$。相乘得

$$
\mathbb P(A_n)\ge
\exp\left(-2K d\sum_{j=0}^{n-1}\rho^j\right)
\ge e^{-Bd},\qquad B=\frac{2K}{1-\rho}.
$$

特别 $\mathbb P(A_n^c)\le1-e^{-Bd}\le Bd$，而 $\mathbb P(A_n)\ge a_0=e^{-BD_Q}>0$。两条路径的边缘恰为 $M_t$ 的相应 $n$ 步分布。

## 172.3 Lipschitz 半范数和振幅的联合衰减

对复 Lipschitz 函数 $g$，定义振幅 $\operatorname{osc}g=\sup_{x,y}|g(x)-g(y)|$。在成功事件 $A_n$ 上末端距离不超过 $\rho^n d$，否则函数差模至多 $\operatorname{osc}g$。由耦合，

$$
|M_t^ng(x)-M_t^ng(y)|
\le\rho^n d\,\operatorname{Lip}g+
\mathbb P(A_n^c)\operatorname{osc}g .
$$

分别用 $Bd$ 与 $1-a_0$ 界失败概率，得到两个估计

$$
\begin{aligned}
\operatorname{Lip}(M_t^ng)&\le\rho^n\operatorname{Lip}g+B\operatorname{osc}g,\\
\operatorname{osc}(M_t^ng)&\le D_Q\rho^n\operatorname{Lip}g+(1-a_0)\operatorname{osc}g .
\end{aligned}
$$

单独的第一式尚不足以推出纯 Lipschitz 几何衰减，因为其第二项没有随时间缩小。取合成半范数 $J(g)=\operatorname{osc}g+\tau\operatorname{Lip}g$，选固定 $\tau>0$ 使 $\tau B\le a_0/2$（若 $B=0$ 可取 $\tau=1$）。再选足够大的正整数 $n_0$ 使 $\rho^{n_0}(D_Q+\tau)\le(1-a_0/2)\tau$。于是

$$
\boxed{J(M_t^{n_0}g)\le(1-a_0/2)J(g).}
$$

对一般 $n=qn_0+r$，$0\le r<n_0$，小余数的算子由上述两估计给 $J(M_t^r g)\le C_1 J(g)$（$r=0$ 时恒等）。重复应用块收缩，得到存在 $C_2<\infty,0<\kappa<1$ 依赖固定 $t,f,T$，使 $J(M_t^ng)\le C_2\kappa^n J(g)$。这不是声称加权核本身仍在原度量下步步 Wasserstein 收缩，而是将近距离的失败概率控制与远距离的统一成功概率结合起来。

## 172.4 不变概率、完整支持和 Lipschitz 谱分离

由于 $M_t$ 是紧空间上的 Feller Markov 核，对任一初始概率的迭代平均 $\nu_N=N^{-1}\sum_{j=0}^{N-1}(M_t^*)^j\nu_0$ 有弱聚点。对连续测试 $g$，$\nu_N(M_tg)-\nu_N(g)=[((M_t^*)^N\nu_0)(g)-\nu_0(g)]/N\to0$，Feller 性允许过弱极限，所以聚点 $\nu_t$ 为不变概率。若有两个不变概率 $\nu,\widetilde\nu$，则对任意 Lipschitz $g$，

$$
|\nu(g)-\widetilde\nu(g)|=|\nu(M_t^ng)-\widetilde\nu(M_t^ng)|
\le\operatorname{osc}(M_t^ng)\to0.
$$

紧度量空间上 Lipschitz 函数一致稠密于连续函数（例如用有限网的 Lipschitz 逼近），故不变概率唯一。并且

$$
\|M_t^ng-\nu_t(g)\|_\infty\le\operatorname{osc}(M_t^ng),\qquad
\operatorname{Lip}(M_t^ng-\nu_t(g))=\operatorname{Lip}(M_t^ng).
$$

由上节合成半范数收缩，得到在复 Lipschitz 范数下 $\|M_t^ng-\nu_t(g)\|_{\mathcal B}\le C_3\kappa^n\|g\|_{\mathcal B}$。定义 $\Pi^M_tg=\nu_t(g)1$，则 $M_t-\Pi^M_t$ 的幂具有几何衰减；与第170章完全相同的预解 Neumann 级数论证给谱包含 $\{1\}\cup\{|\zeta|\le\kappa\}$，其中1是单纯且对应一维谱投影。因为乘法 $h_t$ 及 $1/h_t$ 都是 Lipschitz 空间上的有界逆变换，恒等式 $\mathcal L_t=\lambda_t h_t M_t h_t^{-1}$（两乘法作交替作用）给 $\mathcal L_t$ 的唯一主谱值 $\lambda_t$，以及秩一投影

$$
\Pi_t g=h_t\,\nu_t(g/h_t).
$$

其余谱模不超过 $\kappa\lambda_t<\lambda_t$，且相应残余幂按此比例衰减。

不变概率 $\nu_t$ 还有完整支持。任取非空开集 $O$，选非负 Lipschitz 测试 $g$ 支撑于 $O$ 且在一个非空开子球上正。由第164章逆像格网均匀等分布（或直接用环面格网的网格宽度按 $\rho^n$ 缩小），足够大 $n$ 时每个目标的计重 $n$ 阶逆像至少有一点落入这个子球。所有加权逆像路径权重严格正，所以 $M_t^n g(x)>0$ 对每个 $x$。由 Feller 性和紧性其最小值严格正，不变性给 $\nu_t(g)>0$，故 $\nu_t(O)>0$。最后，由每个逆像 $y$ 满足 $Ty=x$，有 $M_t(g\circ T)=g$，不变性进一步给 $T_*\nu_t=\nu_t$。

以上构造为下一章的全实参数压力奠定基础。我们只断言固定实参数附近有局部统一谱隙，并不从这些常数推断整个无穷参数轴上存在同一个统一的谱比。

## 习题

<div data-mb-exercise="ch172-ex01">

证明 $\mathcal C_K$ 的紧凸性及归一化映射自保持，构造任意实参数的正 Lipschitz 本征函数。

</div>

<div data-mb-exercise="ch172-ex02">

由配对权重的对数比值证明有限逆向路径全匹配概率下界，分别给出近距离和统一失败概率控制。

</div>

<div data-mb-exercise="ch172-ex03">

证明振幅与 Lipschitz 半范数的联合估计，并构造严格块收缩推出几何衰减。

</div>

<div data-mb-exercise="ch172-ex04">

证明不变概率存在唯一、具有完整支持且为正向 $T$ 的不变概率。

</div>

<div data-mb-exercise="ch172-ex05">

从几何衰减推导 $M_t$ 的 Lipschitz 谱分离，并由相似变换计算 $\mathcal L_t$ 的秩一本征投影与剩余幂估计。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十二章)
